/-
General position of the shadows of families of bands modulo the lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.GridRegular
import Canon.Lemmas.Skein.Shadow.Basic

/-!
# General position of shadows

Every family of bands of `ℝ³` modulo the lattice `ℤ² × 0` is isotopic to one whose cores project
regularly to the plane modulo `ℤ²` (`Skein.Shadow.IsRegularCores`): a horizontal shear of `ℝ³`
puts the cores in general position modulo the lattice (`Skein.IsRegularMod`), and the crossings
of such cores are finite in number.

## Main results

* `Skein.Shadow.isRegularCores_of_isRegularMod`: curves in general position modulo the lattice,
  closed modulo the lattice and with finitely many crossings in a period, project regularly.
* `Skein.Shadow.exists_isotopic_isRegularCores`: every family of bands modulo the lattice is
  isotopic to one whose cores project regularly.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Shadow

open Diagram

/-- Two points with the same shadow modulo `ℤ²` have the same vertical projection after a
translation of the second by a vector of the lattice `ℤ² × 0`. -/
theorem SameShadow.exists_vertProj_eq {p q : EuclideanSpace ℝ (Fin 3)} (h : SameShadow p q) :
    ∃ g ∈ gridLattice, vertProj p = vertProj (q + g) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  refine ⟨!₂[(a : ℝ), (b : ℝ), 0], mem_gridLattice.2 ⟨⟨a, by simp⟩, ⟨b, by simp⟩, by simp⟩, ?_⟩
  ext k
  fin_cases k
  · simp [vertProj, ← ha]
  · simp [vertProj, ← hb]

/-- A vector of `ℝ³` whose vertical projection is not zero has a nonzero shadow. -/
theorem shadow_ne_zero_of_vertProj_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (h : vertProj v ≠ 0) :
    shadow v ≠ 0 := by
  intro h0
  apply h
  have h1 : v 0 = 0 := congrArg Prod.fst h0
  have h2 : v 1 = 0 := congrArg Prod.snd h0
  ext k
  fin_cases k
  · simpa [vertProj] using h1
  · simpa [vertProj] using h2

/-- Two vectors of `ℝ³` with linearly independent vertical projections have shadows with nonzero
determinant. -/
theorem det_shadow_ne_zero_of_linearIndependent {a b : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![vertProj a, vertProj b]) : det (shadow a) (shadow b) ≠ 0 := by
  have h1 := planeDet_ne_zero_of_linearIndependent h
  simpa [planeDet, vertProj, det] using h1

/-- **Curves in general position modulo the lattice project regularly.**  Curves of `ℝ³` in
general position modulo the lattice `ℤ² × 0`, closed modulo the lattice, whose crossings modulo
the lattice with parameters in `[0, 1]` are finite in number, project regularly to the plane
modulo `ℤ²`. -/
theorem isRegularCores_of_isRegularMod {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hreg : IsRegularMod gridLattice γ) (hper : ∀ i s, γ i (s + 1) - γ i s ∈ gridLattice)
    (hfin : ∀ i j, ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      crossingParamsMod gridLattice γ i j).Finite) : IsRegularCores γ := by
  obtain ⟨himm, htrans, htriple⟩ := hreg
  have hne : ∀ (p q g : EuclideanSpace ℝ (Fin 3)), g ∈ gridLattice → p 2 ≠ q 2 → p ≠ q + g := by
    intro p q g hg h2 h
    apply h2
    rw [h]
    simp [apply_two_of_mem_gridLattice hg]
  refine ⟨fun i s => shadow_ne_zero_of_vertProj_ne_zero (himm i s), fun i j s s' h h2 => ?_,
    fun i j k s s' s'' h h' h2 h2' => ?_, ?_⟩
  · obtain ⟨g, hg, hv⟩ := h.exists_vertProj_eq
    exact det_shadow_ne_zero_of_linearIndependent
      (htrans i j s s' g hg hv (hne _ _ g hg h2))
  · obtain ⟨g, hg, hv⟩ := h.exists_vertProj_eq
    obtain ⟨g', hg', hv'⟩ := h'.exists_vertProj_eq
    -- the point `j` lies over the point `i`, translated by `-g`
    have hv2 : vertProj (γ j s') = vertProj (γ i s + -g) := by
      have e1 : vertProj (γ j s' + g) = vertProjL (γ j s') + vertProjL g := map_add vertProjL _ _
      have e2 : vertProj (γ i s + -g) = vertProjL (γ i s) + vertProjL (-g) :=
        map_add vertProjL _ _
      rw [e2, map_neg, vertProjL_apply, hv, e1]
      simp [vertProjL_apply]
    rcases htriple j i k s' s s'' (-g) (gridLattice.neg_mem hg) g' hg' hv2 hv' with h3 | h3 | h3
    · exact absurd h3 (hne _ _ _ (gridLattice.neg_mem hg) (Ne.symm h2))
    · exact absurd h3 (hne _ _ _ hg' h2')
    · rw [h3]
      simp [apply_two_of_mem_gridLattice (gridLattice.add_mem hg' (gridLattice.neg_mem hg))]
  · -- finiteness: a double point of the shadow is the fractional part of the shadow of a
    -- crossing with parameters in a period
    have hshift : ∀ (i : Fin n) (s : ℝ), γ i s - γ i (Int.fract s) ∈ gridLattice := by
      intro i s
      have h1 := sub_mem_of_add_one_sub_mem (hper i) ⌊s⌋ (Int.fract s)
      rwa [Int.fract_add_floor] at h1
    refine (Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun j : Fin n =>
      (hfin i j).image fun z : ℝ × ℝ => (Int.fract (γ i z.1 0), Int.fract (γ i z.1 1))).subset ?_
    rintro ⟨x₁, x₂⟩ ⟨hx1, hx2, i, j, s, s', ⟨a, ha⟩, ⟨b, hb⟩, hss, h2⟩
    simp only [mem_iUnion, mem_image]
    have hi := hshift i s
    have hj := hshift j s'
    obtain ⟨hi1, hi2⟩ := sub_mem_gridLattice_iff.1 hi
    obtain ⟨hj1, hj2⟩ := sub_mem_gridLattice_iff.1 hj
    have hss' : SameShadow (γ i (Int.fract s)) (γ j (Int.fract s')) := by
      obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := hi1
      obtain ⟨⟨a₂, ha₂⟩, b₂, hb₂⟩ := hj1
      obtain ⟨⟨a₃, ha₃⟩, b₃, hb₃⟩ := hss
      exact ⟨⟨a₃ - a₁ + a₂, by push_cast; linarith⟩, ⟨b₃ - b₁ + b₂, by push_cast; linarith⟩⟩
    obtain ⟨g, hg, hv⟩ := hss'.exists_vertProj_eq
    refine ⟨i, j, (Int.fract s, Int.fract s'), ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩⟩, g, hg, hv,
      hne _ _ g hg (by rw [← hi2, ← hj2]; exact h2)⟩, ?_⟩
    obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := hi1
    have e1 : Int.fract (γ i (Int.fract s) 0) = x₁ := by
      have : γ i (Int.fract s) 0 = x₁ + ((a - a₁ : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [this, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hx1.1, hx1.2⟩]
    have e2 : Int.fract (γ i (Int.fract s) 1) = x₂ := by
      have : γ i (Int.fract s) 1 = x₂ + ((b - b₁ : ℤ) : ℝ) := by
        push_cast
        linarith
      rw [this, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hx2.1, hx2.2⟩]
    simp only [e1, e2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **General position of shadows.**  Every family of bands modulo the lattice `ℤ² × 0` is
isotopic, in a manifold covered by `ℝ³` with this deck lattice, to a family of bands modulo the
lattice whose cores project regularly. -/
theorem exists_isotopic_isRegularCores [T2Space M] [IsManifold I ∞ M]
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod gridLattice b) :
    ∃ (b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb' : IsBandFamilyMod gridLattice b'),
      (hπ.link hb).IsotopicB (hπ.link hb') ∧ IsRegularCores fun i s => b' i (s, 0) := by
  obtain ⟨b', hb', hiso, hreg, hfin⟩ := hπ.exists_isotopic_isRegularMod_gridLattice hb
  exact ⟨b', hb', hiso, isRegularCores_of_isRegularMod hreg (fun i s => hb'.2.1 i s 0) hfin⟩

end Shadow

end Skein
