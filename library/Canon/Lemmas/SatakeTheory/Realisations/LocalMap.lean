/-
Maps from the lattices of one realisation to those of another.
-/
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.Realisations.WindowFamily

/-!
# From the lattices of one realisation to those of another

Let `ρ` and `σ` be faithful realisations of a group with a normalised integral. Near the point of a
loop in the ambient of `ρ` there is a morphism to the ambient of `σ` which takes the point of every
loop in the first to its point in the second.

## Main results

* `SatakeTheory.exists_localMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix LaurentSeries HopfAlgebra RightComodule
  LanglandsStatement

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A loop of level `N` has level `N` in every representation of the realisation. -/
theorem hasLevel_of_isBounded (σ : MatrixRealisation k H) {N : ℕ} {g : LoopGroup k H k}
    (hg : σ.IsBounded N g) (j : Fin σ.count) : HasLevel (σ.coeff j) N g :=
  matrix_mem_degreeGE σ hg j

/-- **The morphism from the lattices of one realisation to those of another**, near the point of a
loop. -/
theorem exists_localMap {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (ρ σ : MatrixRealisation k H) {N N' : ℕ} {g₀ : LoopGroup k H k} (hg₀ : ρ.IsBounded N g₀)
    (hg₀' : σ.IsBounded N' g₀) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ (ρ.latticeAmbient N k).left)
      (φ : Spec R ⟶ (σ.latticeAmbient N' k).left),
      IsOpenImmersion j ∧
      φ ≫ (σ.latticeAmbient N' k).hom = j ≫ (ρ.latticeAmbient N k).hom ∧
      ρ.loopClosedPoint N g₀ ∈ Set.range j ∧
      ∀ g, ρ.IsBounded N g → σ.IsBounded N' g → ∀ y, j y = ρ.loopClosedPoint N g →
        φ y = σ.loopClosedPoint N' g := by
  obtain ⟨d, J, hJ, x₀, hx₀⟩ := ρ.exists_pointMatrix g₀ N
  let R₀ := MvPolynomial (Grassmannian.ProductVariables J) k
  have hpt₀ : IsPointOf ρ J g₀ (MvPolynomial.aeval x₀) := ⟨hg₀, hx₀⟩
  choose r W J' f hf₀ hdvd hf using fun j ↦ exists_windowFamily ρ hμ (σ.isComatrix j) hJ hpt₀
    (hasLevel_of_isBounded σ hg₀' j)
  let F : R₀ := ∏ j, f j
  let A := Localization.Away F
  let ι : R₀ →ₐ[k] A := IsScalarTower.toAlgHom k R₀ A
  have hunit (j : Fin σ.count) : IsUnit (((W j).map ι).submatrix id (J' j)).det := by
    have h : IsUnit (ι F) := IsLocalization.Away.algebraMap_isUnit F
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact isUnit_of_dvd_unit
      (map_dvd ι ((hdvd j).trans (Finset.dvd_prod_of_mem f (Finset.mem_univ j)))) h
  let j : Spec (CommRingCat.of A) ⟶ (ρ.latticeAmbient N k).left :=
    Spec.map (CommRingCat.ofHom (algebraMap R₀ A)) ≫ ρ.standardChart N k hJ
  let φ : Spec (CommRingCat.of A) ⟶ (σ.latticeAmbient N' k).left :=
    σ.ambientPoint (K := k) N' (fun j ↦ (W j).map ι) J' hunit
  have := ρ.isOpenImmersion_standardChart N k hJ
  have hjo : IsOpenImmersion j := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R₀ A))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R₀) F
    infer_instance
  have hchart (X : R₀ →ₐ[k] k) (g : LoopGroup k H k) (hg : ρ.IsBounded N g) :
      Spec.map (CommRingCat.ofHom X.toRingHom) ≫ ρ.standardChart N k hJ = (ρ.loopPoint N g).left ↔
        IsPointOf ρ J g X := by
    rw [MatrixRealisation.standardChart, ρ.map_ambientPoint (K := k) N _ _ _ _
      fun j ↦ ρ.isUnit_det_map_productNormal N k hJ _ j, eq_comm,
      ρ.loopPoint_left_eq_ambientPoint_iff]
    exact ⟨fun h ↦ ⟨hg, h⟩, fun h ↦ h.2⟩
  have hj (ψ : A →ₐ[k] k) : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom (ψ.comp ι).toRingHom) ≫ ρ.standardChart N k hJ := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine ⟨CommRingCat.of A, j, φ, hjo, ?_, ?_, fun g hg hg' y hy ↦ ?_⟩
  · rw [MatrixRealisation.ambientPoint_hom, Category.assoc, MatrixRealisation.standardChart_hom,
      ← Spec.map_comp]
    rfl
  · have hu (y : Submonoid.powers F) : IsUnit ((MvPolynomial.aeval x₀ : R₀ →ₐ[k] k) y) := by
      obtain ⟨_, n, rfl⟩ := y
      rw [map_pow]
      refine (IsUnit.mk0 _ ?_).pow n
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hf₀ j
    let ψ : A →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers F) hu
    have hψ : ψ.comp ι = MvPolynomial.aeval x₀ := AlgHom.ext fun a ↦ IsLocalization.lift_eq _ a
    have h : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = (ρ.loopPoint N g₀).left := by
      rw [hj, hψ, (hchart _ g₀ hg₀).2 hpt₀]
    exact ⟨_, congrArg (fun h ↦ h.base (IsLocalRing.closedPoint k)) h⟩
  · have hrange : Set.range (ρ.loopPoint N g).left ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
      exact ⟨y, hy⟩
    obtain ⟨u, hu⟩ := Spec.map_surjective (IsOpenImmersion.lift j (ρ.loopPoint N g).left hrange)
    have hfac : Spec.map u ≫ j = (ρ.loopPoint N g).left := by rw [hu, IsOpenImmersion.lift_fac]
    have hw := congrArg (· ≫ (ρ.latticeAmbient N k).hom) hfac
    simp only [j, Category.assoc, MatrixRealisation.standardChart_hom] at hw
    rw [← Spec.map_comp, ← Spec.map_comp,
      show (ρ.loopPoint N g).left ≫ (ρ.latticeAmbient N k).hom = _ from
        Over.w (ρ.loopPoint N g)] at hw
    have hc := Spec.map_injective hw
    let ψ : A →ₐ[k] k :=
      { u.hom with commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
    have hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = (ρ.loopPoint N g).left := hfac
    have hX : IsPointOf ρ J g (ψ.comp ι) := (hchart _ g hg).1 ((hj ψ).symm.trans hψ)
    have hF (j : Fin σ.count) : (ψ.comp ι) (f j) ≠ 0 := by
      have h : IsUnit (ι F) := IsLocalization.Away.algebraMap_isUnit F
      exact ((isUnit_of_dvd_unit (map_dvd ι (Finset.dvd_prod_of_mem f (Finset.mem_univ j)))
        h).map ψ).ne_zero
    have hloop : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ φ = (σ.loopPoint N' g).left := by
      have h' (j : Fin σ.count) :
          IsUnit ((((W j).map ι).map ψ).submatrix id (J' j)).det := by
        rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
        exact (hunit j).map ψ
      rw [σ.map_ambientPoint (K := k) N' _ _ _ ψ h', eq_comm,
        σ.loopPoint_left_eq_ambientPoint_iff]
      intro j
      have hW : ((W j).map ι).map ψ = (W j).map (ψ.comp ι) := rfl
      rw [hW, ← hf j (ψ.comp ι) g hX (hasLevel_of_isBounded σ hg' j) (hF j)]
      rfl
    have hy' : y = (Spec.map (CommRingCat.ofHom ψ.toRingHom)).base (IsLocalRing.closedPoint k) :=
      j.isOpenEmbedding.injective (hy.trans
        (congrArg (fun h ↦ h.base (IsLocalRing.closedPoint k)) hψ).symm)
    rw [hy']
    exact congrArg (fun h ↦ h.base (IsLocalRing.closedPoint k)) hloop

end SatakeTheory

end
