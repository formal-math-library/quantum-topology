/-
The vertical line of an action with the bracket is fixed by one element up to constants.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.Intertwining
import Canon.Lemmas.SkeinStructure.LowerCover
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The vertical line

Let `ι` carry vectors `e μ` indexed by diagrams to `C`, let `B` act on `C` and `W` on their span
with the bracket, agreeing on `(1, 0)` and, up to a constant, on `(0, 1)`, and let `W_(1,0)` add
one cell and the `W_(0,k)` be diagonal with `W_(0,1)` telling a diagram and its covers apart.  Then
the defect `B_(0,k) ι - m^k ι W_(0,k)` commutes with some `B_(1,j)` and with `B_(0,1)`, so it is a
constant as soon as `B_(0,k)` has `ι (e ∅)` as an eigenvector.

## Main results

* `SkeinStructure.exists_vertical_intertwines`: the constant.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall Matrix

/-- The triangle `0, (1, j), (1, j + n)` is empty. -/
theorem isEmptyTriangle_one_left (j : ℤ) {n : ℤ} (hn : n ≠ 0) :
    IsEmptyTriangle (1, j) (0, n) := by
  have h := (isEmptyTriangle_one_zero hn).moveVec
    (⟨!![1, 0; j, 1], by simp [Matrix.det_fin_two]⟩ : SpecialLinearGroup (Fin 2) ℤ)
  simpa [EllipticHall.moveVec] using h

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {s l m : Kˣ} {B : ℤ × ℤ → Module.End K N} {W : ℤ × ℤ → Module.End K M}

/-- An action with the bracket agrees with the model on the whole vertical line up to constants. -/
theorem exists_vertical_intertwines (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (ι : M →ₗ[K] N)
    (hB : ∀ x y, SatisfiesBracket s B x y)
    (hW : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 → SatisfiesBracket s W x y)
    (h10 : ∀ a, B (1, 0) (ι a) = (l : K) • ι (W (1, 0) a))
    (h01 : ∃ e : K, ∀ a, B (0, 1) (ι a) = (m : K) • ι (W (0, 1) a) + e • ι a)
    {b : YoungDiagram → M} (hb : Submodule.span K (Set.range b) = ⊤)
    {f : YoungDiagram → YoungDiagram → K} (hf : ∀ μ : YoungDiagram, ∀ ν ∈ μ.upperCovers, f μ ν ≠ 0)
    (hadd : ∀ μ, W (1, 0) (b μ) = ∑ ν ∈ μ.upperCovers, f μ ν • b ν)
    {w : ℤ → YoungDiagram → K} (hdiag : ∀ k : ℤ, k ≠ 0 → ∀ μ, W (0, k) (b μ) = w k μ • b μ)
    (hne : ∀ μ : YoungDiagram, ∀ ν ∈ μ.upperCovers, w 1 ν ≠ w 1 μ)
    (hinj : ∀ μ : YoungDiagram, ∀ ν ∈ μ.upperCovers, ∀ ν' ∈ μ.upperCovers, w 1 ν = w 1 ν' → ν = ν')
    {k : ℤ} (hk : k ≠ 0) (hbot : ∃ c : K, B (0, k) (ι (b ⊥)) = c • ι (b ⊥)) :
    ∃ d : K, ∀ a, B (0, k) (ι a) = ((m ^ k : Kˣ) : K) • ι (W (0, k) a) + d • ι a := by
  classical
  obtain ⟨e, he⟩ := h01
  have hq1 : qDiff s 1 ≠ 0 := qDiff_ne_zero s hs one_ne_zero
  have hdet : ∀ j n : ℤ, EllipticHall.det (1, j) (0, n) = n := fun j n => by
    simp [EllipticHall.det]
  -- the bracket with the vertical line in both families
  have hdeg : ∀ j : ℤ, deg (1, j) = 1 := fun j => by simp [deg]
  have hBj : ∀ (j n : ℤ) (c : N), qDiff s n • B (1, j + n) c =
      B (1, j) (B (0, n) c) - B (0, n) (B (1, j) c) := fun j n c => by
    have h := LinearMap.congr_fun (hB (1, j) (0, n)) c
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hdet,
      Prod.mk_add_mk, add_zero] at h
    exact h.symm
  have hWj : ∀ (j n : ℤ) (a : M), n ≠ 0 → qDiff s n • W (1, j + n) a =
      W (1, j) (W (0, n) a) - W (0, n) (W (1, j) a) := fun j n a hn => by
    have h := LinearMap.congr_fun (hW (1, j) (0, n) (hdeg j) (isEmptyTriangle_one_left j hn)
      zero_le_one le_rfl) a
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hdet,
      Prod.mk_add_mk, add_zero] at h
    exact h.symm
  -- the first column up to height `j`
  have hcol : ∀ j : ℕ, (∀ a, B (1, (j : ℤ)) (ι a) =
        ((l * m ^ (j : ℤ) : Kˣ) : K) • ι (W (1, (j : ℤ)) a)) ∧
      ∃ g : YoungDiagram → YoungDiagram → K, (∀ μ, ∀ ν ∈ μ.upperCovers, g μ ν ≠ 0) ∧
        ∀ μ, W (1, (j : ℤ)) (b μ) = ∑ ν ∈ μ.upperCovers, g μ ν • b ν := by
    intro j
    induction j with
    | zero => exact ⟨fun a => by simp [h10 a], f, hf, by simpa using hadd⟩
    | succ j ih =>
      obtain ⟨ihB, g, hg, hgb⟩ := ih
      refine ⟨fun a => ?_, fun μ ν => (qDiff s 1)⁻¹ * (g μ ν * (w 1 μ - w 1 ν)), fun μ ν hν =>
        mul_ne_zero (inv_ne_zero hq1) (mul_ne_zero (hg μ ν hν)
          (sub_ne_zero.2 (hne μ ν hν).symm)), fun μ => ?_⟩
      · refine smul_right_injective N hq1 ?_
        show qDiff s 1 • _ = qDiff s 1 • _
        rw [Nat.cast_succ, hBj, smul_comm (qDiff s 1), ← map_smul ι (qDiff s 1),
          hWj _ _ _ one_ne_zero]
        simp only [ihB, he, map_add, map_smul, map_sub, zpow_add, zpow_one, Units.val_mul]
        module
      · rw [Nat.cast_succ, ← inv_smul_smul₀ hq1 (W (1, (j : ℤ) + 1) (b μ)),
          hWj _ _ _ one_ne_zero]
        simp only [hdiag 1 one_ne_zero, map_smul, hgb, map_sum, Finset.smul_sum, smul_smul,
          ← Finset.sum_sub_distrib, ← sub_smul]
        exact Finset.sum_congr rfl fun ν _ => by congr 1; ring
  -- the defect
  set D : M →ₗ[K] N := (B (0, k)).comp ι - ((m ^ k : Kˣ) : K) • ι.comp (W (0, k)) with hD
  have hDa : ∀ a, D a = B (0, k) (ι a) - ((m ^ k : Kˣ) : K) • ι (W (0, k) a) := fun a => rfl
  suffices key : ∃ d : K, ∀ μ, D (b μ) = d • ι (b μ) by
    obtain ⟨d, hd⟩ := key
    refine ⟨d, fun a => ?_⟩
    have h : D = d • ι := LinearMap.ext_on hb (by
      rintro - ⟨μ, rfl⟩
      exact hd μ)
    have ha := LinearMap.congr_fun h a
    rw [hDa, LinearMap.smul_apply] at ha
    rw [← ha]
    abel
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 0 ≤ (j : ℤ) + k := ⟨(-k).toNat, by omega⟩
  obtain ⟨hj1, g, hg, hgb⟩ := hcol j
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = j + k := ⟨((j : ℤ) + k).toNat, Int.toNat_of_nonneg hj⟩
  have hcomm : ∀ a, B (1, (j : ℤ)) (D a) =
      ((l * m ^ (j : ℤ) : Kˣ) : K) • D (W (1, (j : ℤ)) a) := by
    intro a
    have h1 := hBj j k (ι a)
    rw [← hi, (hcol i).1 a, smul_comm, ← map_smul ι (qDiff s k), hi, hWj _ _ _ hk, hj1] at h1
    rw [hDa, hDa, map_sub, map_smul, hj1, sub_eq_iff_eq_add'.1 h1.symm]
    simp only [map_sub, map_smul, zpow_add, Units.val_mul]
    module
  have hB01 : ∀ μ, B (0, 1) (D (b μ)) = ((m : K) * w 1 μ + e) • D (b μ) := by
    intro μ
    have hdet0 : EllipticHall.det (0, 1) (0, k) = 0 := by simp [EllipticHall.det]
    have h1 := LinearMap.congr_fun (hB (0, 1) (0, k)) (ι (b μ))
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hdet0, qDiff_zero,
      zero_smul, LinearMap.zero_apply, sub_eq_zero] at h1
    rw [hDa, hdiag k hk, map_smul ι, map_sub, map_smul, map_smul, h1, he, hdiag 1 one_ne_zero,
      map_smul ι]
    simp only [map_add, map_smul]
    module
  obtain ⟨c, hc⟩ := hbot
  refine ⟨c - ((m ^ k : Kˣ) : K) * w k ⊥, fun ν => ?_⟩
  set d := c - ((m ^ k : Kˣ) : K) * w k ⊥ with hd
  induction hn : ν.card generalizing ν with
  | zero =>
    rw [YoungDiagram.eq_bot_of_card_eq_zero hn, hDa, hdiag k hk, map_smul, hc, smul_smul, hd,
      sub_smul]
  | succ n ih =>
    obtain ⟨μ, hν, hcard⟩ := exists_mem_upperCovers (ν := ν) (by omega)
    have hsum : ∑ ρ ∈ μ.upperCovers, g μ ρ • (D (b ρ) - d • ι (b ρ)) = 0 := by
      have h1 := hcomm (b μ)
      rw [ih μ (by omega), map_smul, hj1, hgb, smul_comm] at h1
      have h2 := smul_right_injective N (Units.ne_zero (l * m ^ (j : ℤ))) h1
      simp only [map_sum, map_smul, Finset.smul_sum] at h2
      rw [Finset.sum_congr rfl fun ρ _ => smul_sub (g μ ρ) _ _, Finset.sum_sub_distrib, ← h2,
        sub_eq_zero]
      exact Finset.sum_congr rfl fun ρ _ => smul_comm _ _ _
    set E : YoungDiagram → K := fun ρ => (m : K) * w 1 ρ + e
    have hmem : ∀ ρ, g μ ρ • (D (b ρ) - d • ι (b ρ)) ∈ (B (0, 1)).eigenspace (E ρ) := fun ρ => by
      refine Submodule.smul_mem _ _ ?_
      rw [Module.End.mem_eigenspace_iff, map_sub, map_smul, hB01, he, hdiag 1 one_ne_zero,
        map_smul ι]
      simp only [E]
      module
    have hEinj : Function.Injective fun ρ : μ.upperCovers => E ρ := fun ρ ρ' h =>
      Subtype.ext (hinj μ ρ ρ.2 ρ' ρ'.2 (mul_left_cancel₀ m.ne_zero (add_right_cancel h)))
    have h0 := iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _ |>.1
      ((B (0, 1)).eigenspaces_iSupIndep.comp hEinj) Finset.univ
      (fun ρ => g μ ρ • (D (b ρ) - d • ι (b ρ))) (fun ρ _ => hmem _)
      (by rwa [Finset.sum_coe_sort μ.upperCovers fun ρ => g μ ρ • (D (b ρ) - d • ι (b ρ))])
      ⟨ν, hν⟩ (Finset.mem_univ _)
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left (hg μ ν hν))

end SkeinStructure

end
