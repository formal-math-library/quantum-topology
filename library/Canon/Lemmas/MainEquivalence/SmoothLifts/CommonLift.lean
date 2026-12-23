/-
Algebras smooth over two bases lift from a closed part of a third.
-/
import Canon.Lemmas.MainEquivalence.SmoothLifts.Derivations
import Canon.Lemmas.MainEquivalence.SmoothLifts.EtaleSection
import Canon.Lemmas.MainEquivalence.SmoothLifts.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Common smooth lifts

Let `S` and `T` be smooth over `P`, and let `B` be smooth over the fibres `S₀` and `T₀` of both
over a closed part of the spectrum of `P`. Near each point `B` is the fibre of an algebra that is
smooth over `S` and over `T`.

## Main results

* `Algebra.exists_common_lift`: the lift, for algebras with étale coordinates;
* `Algebra.exists_common_lift_away`: the lift near a point.
-/

universe u

open MvPolynomial

namespace Algebra

/-- A surjection that inverts an element extends to the localization, with the extended kernel. -/
theorem ker_away_lift {A B : Type*} [CommRing A] [CommRing B] {g : A →+* B} {r : A}
    (hr : IsUnit (g r)) : RingHom.ker (IsLocalization.Away.lift (S := Localization.Away r) r hr) =
      (RingHom.ker g).map (algebraMap A (Localization.Away r)) := by
  refine le_antisymm (fun z hz => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha =>
    (IsLocalization.Away.lift_eq r hr a).trans ha)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
  refine (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit r).pow n)).1 ?_
  rw [ha]
  refine Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_)
  rw [← IsLocalization.Away.lift_eq (S := Localization.Away r) r hr, ← ha, map_mul,
    RingHom.mem_ker.1 hz, zero_mul]

/-- An algebra that is smooth at all points of a closed subscheme is smooth on the locus of a
function that is `1` on this subscheme. -/
theorem exists_smooth_away {T A B : Type*} [CommRing T] [CommRing A] [CommRing B] [Algebra T A]
    [FinitePresentation T A] {g : A →+* B} (hg : Function.Surjective g)
    (h : ∀ (q : Ideal B) [q.IsPrime], IsSmoothAt T (q.comap g)) :
    ∃ u, g u = 1 ∧ Smooth T (Localization.Away u) := by
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (isOpen_smoothLocus (R := T) (A := A)).isClosed_compl
  have htop : J ⊔ RingHom.ker g = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hMg : RingHom.ker g ≤ M := le_sup_right.trans hle
    have : (M.map g).IsPrime := Ideal.map_isPrime_of_surjective hg hMg
    have hcomap : (M.map g).comap g = M := by
      rw [Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot, sup_eq_left]
      exact hMg
    have hmem : (⟨M, hM.isPrime⟩ : PrimeSpectrum A) ∈ (smoothLocus T A)ᶜ :=
      hJ ▸ (PrimeSpectrum.mem_zeroLocus _ _).2 (show J ≤ M from le_sup_left.trans hle)
    rw [show (⟨M, hM.isPrime⟩ : PrimeSpectrum A) = ⟨(M.map g).comap g, inferInstance⟩ from
      PrimeSpectrum.ext hcomap.symm] at hmem
    exact hmem (h (M.map g))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  refine ⟨u, ?_, (basicOpen_subset_smoothLocus_iff_smooth (R := T)).1 fun x hx => ?_⟩
  · rw [← map_one g, ← huv, map_add, RingHom.mem_ker.1 hv, add_zero]
  · by_contra hx'
    exact hx ((PrimeSpectrum.mem_zeroLocus _ _).1 (hJ.le hx') hu)

variable {P S T S₀ T₀ B : Type u} [CommRing P] [CommRing S] [CommRing T] [CommRing S₀] [CommRing T₀]
  [CommRing B] [Algebra P S] [Algebra P T] [Algebra S S₀] [Algebra T T₀] [Algebra S₀ B]
  [Algebra T₀ B] [Smooth P S] [Smooth P T] {I : Ideal P}

/-- **An algebra with étale coordinates over the fibres of two smooth families is the fibre of an
algebra smooth over both.** -/
theorem exists_common_lift {n m : ℕ} [Algebra (MvPolynomial (Fin n) S₀) B]
    [IsScalarTower S₀ (MvPolynomial (Fin n) S₀) B] [IsStandardEtale (MvPolynomial (Fin n) S₀) B]
    {T' : Type u} [CommRing T'] [Algebra T T'] [Algebra P T'] [IsScalarTower P T T']
    [Algebra (MvPolynomial (Fin m) P) T'] [IsScalarTower P (MvPolynomial (Fin m) P) T']
    [Etale (MvPolynomial (Fin m) P) T'] [FormallySmooth T₀ B] (φ : T' →+* B)
    (hφ : φ.comp (algebraMap T T') = (algebraMap T₀ B).comp (algebraMap T T₀))
    (hS : Function.Surjective (algebraMap S S₀)) (hT : Function.Surjective (algebraMap T T₀))
    (hSI : RingHom.ker (algebraMap S S₀) = I.map (algebraMap P S))
    (hTI : RingHom.ker (algebraMap T T₀) = I.map (algebraMap P T))
    (h : ((algebraMap S₀ B).comp (algebraMap S S₀)).comp (algebraMap P S) =
      ((algebraMap T₀ B).comp (algebraMap T T₀)).comp (algebraMap P T)) :
    ∃ (B' : Type u) (_ : CommRing B') (α : S →+* B') (β : T →+* B') (π : B' →+* B),
      α.Smooth ∧ β.Smooth ∧ α.comp (algebraMap P S) = β.comp (algebraMap P T) ∧
        Function.Surjective π ∧ RingHom.ker π = I.map (α.comp (algebraMap P S)) ∧
          π.comp α = (algebraMap S₀ B).comp (algebraMap S S₀) ∧
            π.comp β = (algebraMap T₀ B).comp (algebraMap T T₀) := by
  have hn : Function.Surjective (MvPolynomial.map (σ := Fin n) (algebraMap S S₀)) :=
    MvPolynomial.map_surjective _ hS
  obtain ⟨Q, g, hg, hgc, hgk⟩ := IsStandardEtale.exists_lift (B := B)
    (MvPolynomial.map (σ := Fin n) (algebraMap S S₀)) hn
  choose b hb using fun j => hg (φ (algebraMap (MvPolynomial (Fin m) P) T' (X j)))
  let _ : Algebra S Q.Ring := ((algebraMap (MvPolynomial (Fin n) S) Q.Ring).comp C).toAlgebra
  have : IsScalarTower S (MvPolynomial (Fin n) S) Q.Ring := .of_algebraMap_eq' rfl
  have : Smooth S (MvPolynomial (Fin n) S) := ⟨inferInstance, inferInstance⟩
  have : Smooth S Q.Ring := .comp S (MvPolynomial (Fin n) S) Q.Ring
  let _ : Algebra P Q.Ring := ((algebraMap S Q.Ring).comp (algebraMap P S)).toAlgebra
  have : IsScalarTower P S Q.Ring := .of_algebraMap_eq' rfl
  have : Smooth P Q.Ring := .comp P S Q.Ring
  let _ : Algebra (MvPolynomial (Fin m) P) Q.Ring := (aeval b).toRingHom.toAlgebra
  have hgS (x : S) : g (algebraMap S Q.Ring x) = algebraMap S₀ B (algebraMap S S₀ x) :=
    (DFunLike.congr_fun hgc (C x)).trans ((congrArg _ (map_C _ _)).trans
      (IsScalarTower.algebraMap_apply S₀ (MvPolynomial (Fin n) S₀) B _).symm)
  have hY : g.comp (algebraMap (MvPolynomial (Fin m) P) Q.Ring) =
      φ.comp (algebraMap (MvPolynomial (Fin m) P) T') := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · refine (congrArg g (aeval_C b c)).trans ((hgS _).trans ((DFunLike.congr_fun h c).trans
        ((DFunLike.congr_fun hφ _).symm.trans (congrArg φ ?_))))
      rw [← IsScalarTower.algebraMap_apply P T T', ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply P (MvPolynomial (Fin m) P) T']
    · exact (congrArg g (aeval_X b j)).trans (hb j)
  obtain ⟨B₁, _, _, ψ, g₁, _, hg₁, hgk₁, hgc₁, hgφ₁, hψ⟩ := Etale.exists_section g hg φ hY
  let _ : Algebra S B₁ := ((algebraMap Q.Ring B₁).comp (algebraMap S Q.Ring)).toAlgebra
  let _ : Algebra P B₁ := ((algebraMap Q.Ring B₁).comp (algebraMap P Q.Ring)).toAlgebra
  let _ : Algebra T B₁ := (ψ.comp (algebraMap T T')).toAlgebra
  let _ : Algebra B₁ B := g₁.toAlgebra
  have : IsScalarTower S Q.Ring B₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower P Q.Ring B₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower P S B₁ := .of_algebraMap_eq' rfl
  have : IsScalarTower P T B₁ := .of_algebraMap_eq fun c => by
    refine ((congrArg ψ ?_).trans ((DFunLike.congr_fun hψ (C c)).trans
      (congrArg (algebraMap Q.Ring B₁) (aeval_C b c)))).symm
    rw [← IsScalarTower.algebraMap_apply P T T', ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply P (MvPolynomial (Fin m) P) T']
  have hgT : g₁.comp (algebraMap T B₁) = (algebraMap T₀ B).comp (algebraMap T T₀) :=
    hφ ▸ RingHom.ext fun x => DFunLike.congr_fun hgφ₁ (algebraMap T T' x)
  have : Smooth S B₁ := .comp S Q.Ring B₁
  have : Smooth P B₁ := .comp P Q.Ring B₁
  have : FinitePresentation T B₁ := .of_restrict_scalars_finitePresentation P T B₁
  obtain ⟨u, hu, hus⟩ := exists_smooth_away (T := T) hg₁ fun q _ =>
    isSmoothAt_of_fibre (k := P) (A₀ := T₀) hgT.symm hT hg₁ hTI q
  have hu' : IsUnit (g₁ u) := hu ▸ isUnit_one
  have : Smooth B₁ (Localization.Away u) := .of_isLocalization_Away u
  have : Smooth S (Localization.Away u) := .comp S B₁ _
  refine ⟨Localization.Away u, inferInstance, algebraMap S _, algebraMap T _,
    IsLocalization.Away.lift u hu', RingHom.smooth_algebraMap.2 inferInstance,
    RingHom.smooth_algebraMap.2 hus, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsScalarTower.algebraMap_eq P S _).symm.trans (IsScalarTower.algebraMap_eq P T _)
  · exact fun y => let ⟨x, hx⟩ := hg₁ y
      ⟨algebraMap B₁ _ x, (IsLocalization.Away.lift_eq u hu' x).trans hx⟩
  · rw [ker_away_lift hu', hgk₁, hgk, MvPolynomial.ker_map, hSI, Ideal.map_map, Ideal.map_map,
      Ideal.map_map, Ideal.map_map]
    rfl
  · exact RingHom.ext fun x => (IsLocalization.Away.lift_eq u hu' _).trans
      ((DFunLike.congr_fun hgc₁ _).trans (hgS x))
  · exact RingHom.ext fun x => (IsLocalization.Away.lift_eq u hu' _).trans
      (DFunLike.congr_fun hgT x)

/-- **Near each point, an algebra that is smooth over the fibres of two smooth families is the
fibre of an algebra smooth over both.** -/
theorem exists_common_lift_away [Smooth S₀ B] [Smooth T₀ B]
    (hS : Function.Surjective (algebraMap S S₀)) (hT : Function.Surjective (algebraMap T T₀))
    (hSI : RingHom.ker (algebraMap S S₀) = I.map (algebraMap P S))
    (hTI : RingHom.ker (algebraMap T T₀) = I.map (algebraMap P T))
    (h : ((algebraMap S₀ B).comp (algebraMap S S₀)).comp (algebraMap P S) =
      ((algebraMap T₀ B).comp (algebraMap T T₀)).comp (algebraMap P T)) (q : Ideal B) [q.IsPrime] :
    ∃ s ∉ q, ∃ (B' : Type u) (_ : CommRing B') (α : S →+* B') (β : T →+* B')
      (π : B' →+* Localization.Away s), α.Smooth ∧ β.Smooth ∧
        α.comp (algebraMap P S) = β.comp (algebraMap P T) ∧
          Function.Surjective π ∧ RingHom.ker π = I.map (α.comp (algebraMap P S)) ∧
            π.comp α = (algebraMap B _).comp ((algebraMap S₀ B).comp (algebraMap S S₀)) ∧
              π.comp β = (algebraMap B _).comp ((algebraMap T₀ B).comp (algebraMap T T₀)) := by
  let φ : T →+* B := (algebraMap T₀ B).comp (algebraMap T T₀)
  have hPT : IsSmoothAt P (q.comap φ) := (smoothLocus_eq_univ (R := P) (A := T)).ge (Set.mem_univ
    (⟨q.comap φ, inferInstance⟩ : PrimeSpectrum T))
  have hSB : IsSmoothAt S₀ q := (smoothLocus_eq_univ (R := S₀) (A := B)).ge (Set.mem_univ
    (⟨q, inferInstance⟩ : PrimeSpectrum B))
  obtain ⟨f, hf, m, _, _, _⟩ := hPT.exists_isStandardEtale_mvPolynomial
  obtain ⟨s, hs, n, _, _, _⟩ := hSB.exists_isStandardEtale_mvPolynomial
  let B₁ := Localization.Away s
  let B₂ := Localization.Away (algebraMap B B₁ (φ f))
  have : IsLocalization.Away (s * φ f) B₂ := .mul' B₁ _ _ _
  have : IsStandardEtale (MvPolynomial (Fin n) S₀) B₂ :=
    .of_isLocalizationAway (S := B₁) (algebraMap B B₁ (φ f))
  have hS₀ : algebraMap S₀ B₂ = (algebraMap B B₂).comp (algebraMap S₀ B) :=
    IsScalarTower.algebraMap_eq S₀ B B₂
  have hT₀ : algebraMap T₀ B₂ = (algebraMap B B₂).comp (algebraMap T₀ B) :=
    IsScalarTower.algebraMap_eq T₀ B B₂
  have hu : IsUnit ((algebraMap B B₂).comp φ f) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap B B₂) (dvd_mul_left (φ f) s))
      (IsLocalization.Away.algebraMap_isUnit (s * φ f))
  have hφ : (IsLocalization.Away.lift (S := Localization.Away f) f hu).comp (algebraMap T _) =
      (algebraMap T₀ B₂).comp (algebraMap T T₀) :=
    (IsLocalization.Away.lift_comp f hu).trans (hT₀ ▸ rfl)
  have hP : ((algebraMap S₀ B₂).comp (algebraMap S S₀)).comp (algebraMap P S) =
      ((algebraMap T₀ B₂).comp (algebraMap T T₀)).comp (algebraMap P T) := by
    rw [hS₀, hT₀]
    exact RingHom.ext fun c => congrArg (algebraMap B B₂) (DFunLike.congr_fun h c)
  obtain ⟨B', _, α, β, π, hα, hβ, hαβ, hπ, hπI, hπα, hπβ⟩ :=
    exists_common_lift (n := n) (m := m) _ hφ hS hT hSI hTI hP
  let e : B₂ ≃ₐ[B] Localization.Away (s * φ f) := IsLocalization.algEquiv (.powers (s * φ f)) _ _
  refine ⟨s * φ f, ‹q.IsPrime›.mul_notMem hs hf, B', _, α, β, e.toRingHom.comp π, hα, hβ, hαβ,
    e.surjective.comp hπ, ?_, ?_, ?_⟩
  · exact (RingHom.ker_comp_of_injective _ e.injective).trans hπI
  · refine RingHom.ext fun x => (congrArg e (DFunLike.congr_fun (hS₀ ▸ hπα) x)).trans ?_
    exact e.commutes _
  · refine RingHom.ext fun x => (congrArg e (DFunLike.congr_fun (hT₀ ▸ hπβ) x)).trans ?_
    exact e.commutes _

end Algebra
