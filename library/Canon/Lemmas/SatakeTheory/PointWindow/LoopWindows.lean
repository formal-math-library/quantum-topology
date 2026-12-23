import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows
import Canon.Lemmas.SatakeTheory.PointWindow.LatticeFamilies

/-!
# Windows see the classes of loops

The point of a loop of level `N` in the lattice ambient is natural in the algebra, and two loops of
level `N` over one algebra have the same point exactly when they differ by an arc on the right.

## Main results

* `SatakeTheory.OneLabel.map_windowPoint`: naturality.
* `SatakeTheory.OneLabel.windowPoint_eq_iff`: equality.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian HopfAlgebra
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open scoped LaurentSeries Matrix PowerSeries

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem matrix_map (f : R →ₐ[k] S) (g : LoopGroup k H R) (j : Fin ρ.count) :
    ρ.matrix (pointsMap k H (mapCoeffAlgHom f) g) j = (ρ.matrix g j).map (mapCoeffAlgHom f) :=
  rfl

theorem HasPoleOrder.map {g : LoopGroup k H R} (hg : HasPoleOrder ρ N g) (f : R →ₐ[k] S) :
    HasPoleOrder ρ N (pointsMap k H (mapCoeffAlgHom f) g) := fun j a b i hi => by
  rw [matrix_map, Matrix.map_apply, coeff_mapCoeffAlgHom, hg j a b i hi, map_zero]

theorem HasLevel.map {g : LoopGroup k H R} (hg : HasLevel ρ N g) (f : R →ₐ[k] S) :
    HasLevel ρ N (pointsMap k H (mapCoeffAlgHom f) g) := by
  refine ⟨hg.1.map f, ?_⟩
  rw [← map_inv]
  exact hg.2.map f

theorem windowMatrix_apply (g : LoopGroup k H R) (j : Fin ρ.count) (p q : ρ.Slots j N) :
    windowMatrix ρ N g j p q = (ρ.matrix g j q.down.1 p.down.1).coeff
      ((q.down.2 : ℤ) - N - p.down.2) := by
  rw [windowMatrix, bandMatrix, Matrix.of_apply, band_apply, bandVec, Matrix.mulVec_single]
  have e : ((q.down.2 : ℤ) + -N) = (q.down.2 - N - p.down.2) + (p.down.2 + 0) := by ring
  change (ρ.matrix g j q.down.1 p.down.1 * HahnSeries.single _ 1).coeff _ = _
  rw [e, HahnSeries.coeff_mul_single_add, mul_one]

theorem windowMatrix_map (f : R →ₐ[k] S) (g : LoopGroup k H R) (j : Fin ρ.count) :
    windowMatrix ρ N (pointsMap k H (mapCoeffAlgHom f) g) j = (windowMatrix ρ N g j).map f := by
  ext p q
  rw [windowMatrix_apply, matrix_map, Matrix.map_apply, coeff_mapCoeffAlgHom, Matrix.map_apply,
    windowMatrix_apply]

/-- **The point of a loop is natural in the algebra.** -/
theorem map_windowPoint {g : LoopGroup k H R} (hg : HasLevel ρ N g) (f : R →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ windowPoint hg = windowPoint (hg.map f) := by
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  refine IsLatticePoint.unique (K := k) (hg.map f).projective ?_ (isLatticePoint_windowPoint _)
  convert (isLatticePoint_windowPoint hg).map S using 2 with j
  rw [windowKernel, windowKernel, extendSubmodule_ker_of_mul_mul (hg.windowMatrix_mul_mul j),
    windowMatrix_map]
  rfl

variable {g g' : LoopGroup k H R}

/-- A loop of level zero is an arc. -/
theorem HasLevel.exists_toLoopGroup_eq (hg : HasLevel ρ 0 g) :
    ∃ a, ArcGroup.toLoopGroup k H R a = g := by
  let ψ : R⟦X⟧ →ₐ[k] R⸨X⸩ := LaurentSeries.ofPowerSeriesAlgHom k R
  have hψ {x : R⸨X⸩} (h : ∀ i < -((0 : ℕ) : ℤ), x.coeff i = 0) : x ∈ ψ.range := by
    obtain ⟨y, rfl⟩ := exists_ofPowerSeries (m := 0) h
    exact ⟨y, (one_mul _).symm⟩
  have hle : ∀ x : H, g.val.ofConv x ∈ ψ.range := by
    suffices (⊤ : Subalgebra k H) ≤ ψ.range.comap g.val.ofConv from fun x => this Algebra.mem_top
    rw [← ρ.generates, Algebra.adjoin_le_iff]
    simp only [Set.iUnion_subset_iff]
    rintro j a b x (rfl | rfl)
    · exact hψ (hg.1 j a b)
    · have e : g = pointsMap k H g.val.ofConv (universalPoint k H) :=
        Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
      have h : g⁻¹ = pointsMap k H g.val.ofConv (universalPoint k H)⁻¹ := by
        rw [map_inv, ← e]
      refine hψ fun i hi => ?_
      have h' := hg.2 j a b i hi
      rwa [h] at h'
  let e := AlgEquiv.ofInjective ψ HahnSeries.ofPowerSeries_injective
  refine ⟨HopfAlgebra.Points.ofAlgHom k H (e.symm.toAlgHom.comp (g.val.ofConv.codRestrict _ hle)),
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g.val.ofConv.codRestrict _ hle x))

/-- The columns of a loop are combinations of those of a loop with the same window. -/
theorem HasLevel.hasPoleOrder_inv_mul (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g')
    (h : ∀ j, windowKernel ρ N g j = windowKernel ρ N g' j) : HasPoleOrder ρ 0 (g⁻¹ * g') := by
  intro j a b i hi
  set B := bandMatrix (2 * N) (-N) 0 (ρ.matrix g⁻¹ j *ᵥ ·)
  have hB : windowMatrix ρ N g' j * B * windowMatrix ρ N g j = windowMatrix ρ N g' j := by
    refine Matrix.ext_of_mulVec_single fun p => ?_
    have hp := (h j).le (mulVec_sub_mem_ker (hg.windowMatrix_mul_mul j) (Pi.single p 1))
    rw [windowKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hp
    exact hp.symm
  have hψ := hg.1.isFiltered j
  have hψ' := hg'.1.isFiltered j
  set v : Fin (ρ.size j) → R⸨X⸩ := Pi.single b 1
  have hv : v ∈ orderGE R (ρ.size j) 0 := fun a i hi => by
    change ((Pi.single b 1 : Fin (ρ.size j) → R⸨X⸩) a).coeff i = 0
    rw [Pi.single_apply, apply_ite (fun x : R⸨X⸩ => x.coeff i), HahnSeries.coeff_one,
      if_neg hi.ne, HahnSeries.coeff_zero, ite_self]
  set c := band (2 * N) 0 v ᵥ* (windowMatrix ρ N g' j * B)
  set w : Fin (ρ.size j) → R⸨X⸩ := ∑ p, c p • bandVec R 0 p with hw
  have hw0 : w ∈ orderGE R (ρ.size j) 0 :=
    sum_mem fun p _ => Submodule.smul_mem _ _ (bandVec_mem 0 p)
  have hbw : band (2 * N) 0 w = c := by
    rw [hw, map_sum]
    simp only [map_smul, band_bandVec]
    exact (pi_eq_sum_univ' c).symm
  have e : band (2 * N) (-N) (ρ.matrix g' j *ᵥ v - ρ.matrix g j *ᵥ w) = 0 := by
    rw [map_sub, hψ.band_apply (zero_add _).symm hw0, hψ'.band_apply (zero_add _).symm hv, hbw]
    change band (2 * N) 0 v ᵥ* windowMatrix ρ N g' j - c ᵥ* windowMatrix ρ N g j = 0
    rw [Matrix.vecMul_vecMul, hB, sub_self]
  have hr : ρ.matrix g' j *ᵥ v - ρ.matrix g j *ᵥ w ∈ orderGE R (ρ.size j) N := by
    have hm : ρ.matrix g' j *ᵥ v - ρ.matrix g j *ᵥ w ∈ orderGE R (ρ.size j) (-N) :=
      sub_mem (zero_add (-N : ℤ) ▸ hψ'.map_mem hv) (zero_add (-N : ℤ) ▸ hψ.map_mem hw0)
    have := sub_sum_mem (L := 2 * N) hm
    simp only [e, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at this
    rwa [show (-N : ℤ) + ((2 * N : ℕ) : ℤ) = N by push_cast; ring] at this
  have hr' := add_mem ((hg.2.isFiltered j).map_mem hr) ((add_neg_cancel (N : ℤ)).symm ▸ hw0)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrix_inv_mul,
    Matrix.one_mulVec, sub_add_cancel, ← matrix_mul, Matrix.mulVec_single_one] at hr'
  exact hr' a i (by simpa using hi)

/-- **Loops have the same window exactly when they differ by an arc on the right.** -/
theorem windowPoint_eq_iff (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g') :
    windowPoint hg = windowPoint hg' ↔ ∃ a, g * ArcGroup.toLoopGroup k H R a = g' := by
  constructor
  · intro h
    have h' : IsLatticePoint (K := k) (windowKernel ρ N g') (windowPoint hg) := by
      rw [h]
      exact isLatticePoint_windowPoint hg'
    have hW := IsLatticePoint.family_unique (K := k) hg.projective hg'.projective
      (isLatticePoint_windowPoint hg) h'
    have h₀ : HasLevel ρ 0 (g⁻¹ * g') := by
      refine ⟨hg.hasPoleOrder_inv_mul hg' (congrFun hW), ?_⟩
      rw [mul_inv_rev, inv_inv]
      exact hg'.hasPoleOrder_inv_mul hg (congrFun hW.symm)
    obtain ⟨a, ha⟩ := h₀.exists_toLoopGroup_eq
    exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩
  · rintro ⟨a, rfl⟩
    have hW (j) : windowKernel ρ N (g * ArcGroup.toLoopGroup k H R a) j = windowKernel ρ N g j := by
      have h := hg.windowKernel_mul_loops_mul (R := .of k R) (DiscChange.id _) 1 j a
      have e : discMap ρ (DiscChange.id (.of k R)) (1 : ArcGroup k H R) j = id := funext fun v => by
        rw [discMap, map_one, matrix_one, Matrix.one_mulVec]
        rfl
      rw [map_one, one_mul, discMatrix, e, bandMatrix_id, Matrix.mulVecLin_one] at h
      exact h
    refine IsLatticePoint.unique (K := k) hg.projective (isLatticePoint_windowPoint hg) ?_
    rw [← funext hW]
    exact isLatticePoint_windowPoint hg'

end SatakeTheory.OneLabel

end
