/-
The complement of the band of a core.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Side

/-!
# The two sides of the band of a core

The band of a core parts the other two cores: what it leaves of the manifold are two open solid
tori round them, each glued to the band along the boundary of a closed one. They run as often
round in a period as the multiplicity of their core, and their seams turn by the Seifert rules.

## Main results

* `Manifold3.SeifertBlocks.exists_isOppositeCusp`: the other cusps on the two sides.
* `Manifold3.SeifertBlocks.exists_coreBand_sides`: the complement of the band.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open Port SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

theorem one_add_ne_zero_of_mem_ball {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) : 1 + v ≠ 0 := fun he => by
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hv
  exact lt_irrefl _ hv

/-- The opposite cusp with a constant factor. -/
theorem isOppositeCusp_const {i j : Fin 3} {ε : ℤ} {c : ℂ} (hε : ε = 1 ∨ ε = -1) (hj : j ≠ i)
    (hc : c ≠ 0)
    (hcusp : ∀ v : ℂ, v ≠ 0 → 1 + v ≠ 0 → cusp j (v * c) = cusp i (sideCoord i ε v)) :
    IsOppositeCusp i j ε fun _ => c :=
  ⟨hε, hj, continuousOn_const, fun _ _ => hc,
    fun v hv h0 => hcusp v h0 (one_add_ne_zero_of_mem_ball hv)⟩

/-- The opposite cusp with a factor `c / (1 + v)`. -/
theorem isOppositeCusp_div {i j : Fin 3} {ε : ℤ} {c : ℂ} (hε : ε = 1 ∨ ε = -1) (hj : j ≠ i)
    (hc : c ≠ 0)
    (hcusp : ∀ v : ℂ, v ≠ 0 → 1 + v ≠ 0 → cusp j (v * (c / (1 + v))) = cusp i (sideCoord i ε v)) :
    IsOppositeCusp i j ε fun v => c / (1 + v) :=
  ⟨hε, hj, continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun _ hv => one_add_ne_zero_of_mem_ball hv,
    fun _ hv => div_ne_zero hc (one_add_ne_zero_of_mem_ball hv),
    fun v hv h0 => hcusp v h0 (one_add_ne_zero_of_mem_ball hv)⟩

/-- **Each side of the band has one of the other cusps.** -/
theorem exists_isOppositeCusp (i : Fin 3) : ∃ (j k : Fin 3) (κ κ' : ℂ → ℂ),
    IsOppositeCusp i j 1 κ ∧ IsOppositeCusp i k (-1) κ' ∧ j ≠ k := by
  fin_cases i
  · refine ⟨2, 1, _, _, isOppositeCusp_div (c := -4) (Or.inl rfl) (by decide) (by norm_num) ?_,
      isOppositeCusp_div (c := 4) (Or.inr rfl) (by decide) (by norm_num) ?_, by decide⟩ <;>
    · intro v h0 h1
      have : v + 1 ≠ 0 := by rwa [add_comm]
      simp [cusp, sideCoord, otherSign]
      field_simp
      ring
  · refine ⟨2, 0, _, _, isOppositeCusp_const (c := 4) (Or.inl rfl) (by decide) (by norm_num) ?_,
      isOppositeCusp_div (c := 4) (Or.inr rfl) (by decide) (by norm_num) ?_, by decide⟩
    · intro v h0 h1
      simp [cusp, sideCoord, otherSign]
    · intro v h0 h1
      have : v + 1 ≠ 0 := by rwa [add_comm]
      simp [cusp, sideCoord, otherSign]
      field_simp
      ring
  · refine ⟨1, 0, _, _, isOppositeCusp_const (c := -4) (Or.inl rfl) (by decide) (by norm_num) ?_,
      isOppositeCusp_const (c := -4) (Or.inr rfl) (by decide) (by norm_num) ?_, by decide⟩
    · intro v h0 h1
      simp [cusp, sideCoord, otherSign]
      ring
    · intro v h0 h1
      simp [cusp, sideCoord, otherSign]
      field_simp
      ring

/-- A point off the three cusps is the image of a point off its cusps. -/
theorem exists_cusp_eq {i : Fin 3} {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    ∃ ξ, ξ ≠ 0 ∧ ξ ≠ 4 * otherSign i ∧ cusp i ξ = z := by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 hz.2
  fin_cases i
  · refine ⟨4 / z, div_ne_zero (by norm_num) hz.1, fun he => hz.2 ?_, ?_⟩
    · simp [otherSign] at he
      field_simp [hz.1] at he
      exact he.symm
    · simp [cusp]
  · refine ⟨4 * z, mul_ne_zero (by norm_num) hz.1, fun he => hz.2 ?_, ?_⟩
    · simpa [otherSign] using he
    · simp [cusp]
  · refine ⟨4 * (z - 1), mul_ne_zero (by norm_num) h1, fun he => hz.1 ?_, ?_⟩
    · simp [otherSign] at he
      linear_combination he / 4
    · simp [cusp]

variable (hβ : ∀ i, 0 < β i)

include hβ in
/-- The edge of the band covers its core. -/
theorem openTorus_core_mem_band (i : Fin 3) (u : Circle) :
    B.openTorus i (0, u) ∈ B.coreBand i '' strip := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  refine ⟨(-1, s / (2 * π * β i)), show |(-1 : ℝ)| ≤ 1 by simp, ?_⟩
  rw [(coreBand_edge hβ _).1, cast_coreIndex hβ, B.openTorus_exp]
  show B.torus i _ = _
  refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, 0, ?_⟩
  have : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  push_cast
  field_simp
  ring

include hβ in
/-- **The band of a core parts the manifold into two solid tori round the other cores.** -/
theorem exists_coreBand_sides [T2Space M] (i : Fin 3) :
    ∃ (j k : Fin 3) (U U' : Set M) (Φ Φ' : C(SolidTorus, M)) (ψ ψ' : C(ℝ × ℝ, Cover)),
      j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ Disjoint U U' ∧ U ∪ U' = (B.coreBand i '' strip)ᶜ ∧
      IsStripSide (B.coreBand i) U Φ ψ (-(α i : ℝ) / (2 * β i)) (β j) (-α j) ∧
      IsStripSide (B.coreBand i) U' Φ' ψ' ((α i : ℝ) / (2 * β i)) (β k) (α k) := by
  obtain ⟨j, k, κ, κ', h, h', hjk⟩ := exists_isOppositeCusp i
  have hS := B.isStripSide_coreBand hβ h
  have hS' := B.isStripSide_coreBand hβ h'
  simp only [Int.cast_one, neg_mul, one_mul] at hS
  simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul] at hS'
  refine ⟨j, k, B.sideRegion i j 1, B.sideRegion i k (-1), _, _, _, _, h.ne, h'.ne, hjk, ?_, ?_,
    by convert hS using 1, hS'⟩
  · rw [Set.disjoint_left]
    rintro _ (⟨u, rfl⟩ | ⟨e, v, h0, hlt, rfl⟩) (⟨u', hu⟩ | ⟨e', v', h0', hlt', he⟩)
    · exact hjk ((B.torus_eq_iff _ _ _ _ _ _).1 hu).1.symm
    · exact B.openTorus_zero_ne_circleChart hβ _ _ _ (cusp_sideCoord_mem h' h0'
        fun he => by rw [he, norm_neg, norm_one] at hlt'; linarith) he.symm
    · exact B.openTorus_zero_ne_circleChart hβ _ _ _ (cusp_sideCoord_mem h h0
        fun he => by rw [he, norm_neg, norm_one] at hlt; linarith) hu
    · rw [B.circleChart_eq_iff hβ (cusp_sideCoord_mem h' h0'
        fun he => by rw [he, norm_neg, norm_one] at hlt'; linarith) (cusp_sideCoord_mem h h0
        fun he => by rw [he, norm_neg, norm_one] at hlt; linarith)] at he
      have hξ := cusp_injective he.2
      rw [sideCoord, sideCoord, zpow_one, zpow_neg_one] at hξ
      have hv : v'⁻¹ = v := add_left_cancel (mul_left_cancel₀
        (mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))) hξ)
      have h2 : 1 < ‖v‖ := by
        rw [← hv, norm_inv]
        exact one_lt_inv₀ (norm_pos_iff.2 h0') |>.2 hlt'
      linarith
  ext p
  constructor
  · rintro hp ⟨z, hz, rfl⟩
    rcases hp with hp | hp
    · exact hS.boundary_notMem _ (hS.boundary z hz) (by rwa [hS.lift z hz])
    · exact hS'.boundary_notMem _ (hS'.boundary z hz) (by rwa [hS'.lift z hz])
  intro hp
  rcases B.exists_eq_circleChart_or_core hβ p with ⟨e, z, hz, rfl⟩ | ⟨l, u, rfl⟩
  · obtain ⟨ξ, hξ0, hξ4, rfl⟩ := exists_cusp_eq (i := i) hz
    have hσ : (4 : ℂ) * otherSign i ≠ 0 :=
      mul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [norm_otherSign]))
    set y := ξ / (4 * otherSign i) - 1
    have hξ : ξ = sideCoord i 1 y := by
      rw [sideCoord, zpow_one, add_sub_cancel, mul_div_cancel₀ _ hσ]
    have hy0 : y ≠ 0 := fun he => hξ4 (by rw [hξ, sideCoord, he]; simp)
    have hy1 : y ≠ -1 := fun he => hξ0 (by rw [hξ, sideCoord, he]; simp)
    rcases lt_trichotomy ‖y‖ 1 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨e, y, hy0, hlt, by rw [hξ]⟩)
    · obtain ⟨x, hx, he⟩ := B.exists_sideFun_eq (i := i) (j := j) (ε := 1) (κ := κ) hβ e hy0 hy1
        heq.le
      rw [heq, Real.one_rpow] at hx
      have hxb : x ∉ openSolidTorus := fun hm => by
        have hm' : ‖(x.2 : ℂ)‖ < 1 := hm
        linarith
      obtain ⟨w, hw, hwx⟩ := B.exists_sideLift_eq hβ h hxb
      refine absurd ⟨w, hw, ?_⟩ hp
      rw [← B.sideFun_sideLift hβ h hw, hwx, he, hξ]
    · refine Or.inr (Or.inr ⟨e, y⁻¹, inv_ne_zero hy0, ?_, ?_⟩)
      · rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      · rw [hξ, sideCoord, sideCoord, zpow_neg_one, inv_inv, zpow_one]
  · have key : ∀ i j k l : Fin 3, j ≠ i → k ≠ i → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
    rcases key i j k l h.ne h'.ne hjk with rfl | rfl | rfl
    · exact absurd (B.openTorus_core_mem_band hβ _ u) hp
    · exact Or.inl (Or.inl ⟨u, rfl⟩)
    · exact Or.inr (Or.inl ⟨u, rfl⟩)

end Manifold3.SeifertBlocks

end
