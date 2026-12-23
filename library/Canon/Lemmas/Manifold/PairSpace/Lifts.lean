/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CornerGluing.Lifts
import Canon.Lemmas.Manifold.PairSpace.Coordinates
import Canon.Lemmas.Manifold.PairSpace.PolarMaps

/-!
# Polar coordinates map to the compactified pairs

The polar coordinates in which a propagator is read map smoothly to the compactified space of pairs
of distinct finite points: they are normalised to the coordinates of a piece.

## Main results

* `Manifold.PairPolar.IsStandard.exists_lift`: the lifts, in charts of the compactified space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A vector that is not zero has an entry that is not zero. -/
theorem exists_sign_mul_pos {w : E₃} (hw : w ≠ 0) :
    ∃ (l : Fin 3) (ε : ℤˣ), 0 < ((ε : ℤ) : ℝ) * w l := by
  obtain ⟨l, hl⟩ : ∃ l, w l ≠ 0 := by
    by_contra! h
    exact hw (PiLp.ext h)
  rcases lt_or_gt_of_ne hl with h | h
  · exact ⟨l, -1, by simpa using h⟩
  · exact ⟨l, 1, by simpa using h⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} (he : IsEndParametrisation o e)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

open PairSpace in
/-- Polar parameters `(r, t, w, v)` that depend smoothly on other parameters give a lift. -/
theorem PairPiece.exists_lift_of_polar {i : PairPiece M} {D : Set P} {Q : P → M × M}
    {κ : P → ℝ × ℝ × E₃ × E₃} (hκ : ContDiff ℝ ∞ κ) {a : P} (ha : a ∈ D) (hai : κ a ∈ i.polarSet)
    (hap : i.IsPositivePolar (κ a)) (h : ∀ b ∈ D, κ b ∈ i.polarSet → 0 ≤ (κ b).1 ∧ 0 ≤ (κ b).2.1 ∧
      ∀ x : PairModel, pairModel x = i.ofPolar (κ b) → i.IsPositive x →
        x ∈ i.domain he.chart ∧ i.pair he.chart x = Q b) :
    ∃ (c : PairSpace he) (U : Set P) (ν : P → E₃ × E₃), IsOpen U ∧ a ∈ U ∧
      ContDiffOn ℝ ∞ ν (U ∩ D) ∧ ∀ b ∈ U ∩ D, ν b ∈ (extChartAt pairModel c).target ∧
        blowDown he ((extChartAt pairModel c).symm (ν b)) = Q b := by
  refine GluingPieces.exists_extChartAt_lift (P := pairPieces he) (i := i)
    (O := κ ⁻¹' (i.polarSet ∩ {q | i.IsPositivePolar q})) (ν := i.ofPolar ∘ κ)
    (fun i => (PairPiece.contMDiffOn_pair he.chart_mem_maximalAtlas i).continuousOn) ha
    ((i.isOpen_polarSet.inter i.isOpen_isPositivePolar).preimage hκ.continuous) ⟨hai, hap⟩
    (i.contDiffOn_ofPolar.comp hκ.contDiffOn fun b hb => hb.1.1) fun b hb => ?_
  obtain ⟨h1, h2, h3⟩ := h b hb.2 hb.1.1
  obtain ⟨x, hx, hxp⟩ := exists_pairModel_eq_ofPolar hb.1.1 h1 h2 hb.1.2
  exact ⟨x, (h3 x hx hxp).1, hx, (h3 x hx hxp).2⟩

namespace PairPolar

variable {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The points of a piece whose coordinates are known. -/
theorem mem_domain_of_coords {i : PairPiece M} {ψ : OpenPartialHomeomorph M E₃} {x : PairModel}
    {u v : E₃} {z : M × M} (hx : i.coords (pairModel x) = (u, v)) (hp : i.IsPositive x)
    (hu : u ∈ (i.charts ψ).1.target) (hv : v ∈ (i.charts ψ).2.target)
    (hz : ((i.charts ψ).1.symm u, (i.charts ψ).2.symm v) = z)
    (ha : i.pair ψ x = z → i.IsAllowed ψ x) : x ∈ i.domain ψ ∧ i.pair ψ x = z := by
  have h : i.pair ψ x = z := by rw [PairPiece.pair, hx, hz]
  refine ⟨⟨⟨hp, ?_, ?_⟩, ha h⟩, h⟩
  · rw [hx]
    exact hu
  · rw [hx]
    exact hv

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The vectors of the two points near infinity, up to a common factor. -/
theorem vectors_double_ofPolar {s : PairFace} {k l : Fin 3} {ε' ε : ℤˣ} {q : ℝ × ℝ × E₃ × E₃}
    (hq : q ∈ (.double s k ε' l ε : PairPiece M).polarSet) {x : PairModel}
    (hx : pairModel x = (.double s k ε' l ε : PairPiece M).ofPolar q) :
    normalVector k ε' x.2.1 = (((ε' : ℤ) : ℝ) * q.2.2.2 k)⁻¹ • q.2.2.2 ∧
      polarVector l ε x.1.1 = (((ε' : ℤ) : ℝ) * q.2.2.2 k)⁻¹ • q.2.1 • q.2.2.1 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  rw [show x.1.1 = _ from h1, show x.2.1 = _ from h2]
  refine ⟨normalVector_polarCoords (right_ne_zero_of_mul (ne_of_gt hq.2)), ?_⟩
  exact (polarVector_polarCoords (right_ne_zero_of_mul (ne_of_gt hq.1))).trans
    (by rw [smul_smul, div_eq_inv_mul])

open PairSpace in
/-- **Polar coordinates map to the compactified pairs**, smoothly in its charts. -/
theorem IsStandard.exists_lift {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (hr : r ≤ 1)
    {p : PairPolar M P} (hp : p.IsStandard e r τ) {a : P} (ha : a ∈ p.domain) :
    ∃ (c : PairSpace he) (U : Set P) (ν : P → E₃ × E₃), IsOpen U ∧ a ∈ U ∧
      ContDiffOn ℝ ∞ ν (U ∩ p.domain) ∧ ∀ b ∈ U ∩ p.domain, ν b ∈ (extChartAt pairModel c).target ∧
        blowDown he ((extChartAt pairModel c).symm (ν b)) = p.pair b := by
  have hball : ∀ {w : E₃}, ‖w‖ < r → w ∈ he.chart.target := fun {w} hw =>
    mem_ball_zero_iff.2 (hw.trans_le hr)
  have hc : ∀ t : ℝ, 0 < t + (1 + |t|) := fun t => by linarith [neg_abs_le t]
  cases hp with
  | diagonal x₀ =>
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.1.2.2.2
    set i : PairPiece M := .single .diagonal x₀ l ε (1 + |a.1 0|) with hi
    refine i.exists_lift_of_polar he (κ := fun q : E₃ × ℝ × E₃ => ((1 : ℝ), q.2.1, q.2.2, q.1))
      (by fun_prop) ha (show 0 < ((ε : ℤ) : ℝ) * a.2.2 l from hl) (hc _) fun b hb hbi =>
        ⟨zero_le_one, hb.1.2.2.1, fun x hx hxp => mem_domain_of_coords (u := b.1)
          (v := b.1 + b.2.1 • b.2.2) ?_ hxp ?_ ?_ rfl fun h => ?_⟩
    · rw [hx]
      exact PairPiece.coords_ofPolar (i := i) (s := .diagonal) rfl hbi
    · have := hb.1.1
      rw [extChartAt_target] at this
      exact this.1
    · have := hb.1.2.1
      rw [extChartAt_target] at this
      exact this.1
    · exact ⟨h ▸ hb.2.1, h ▸ hb.2.2⟩
  | first x₀ =>
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.2.1
    set i : PairPiece M := .single .first x₀ l ε (1 + |a.2.2 0|) with hi
    refine i.exists_lift_of_polar he (κ := fun q : ℝ × E₃ × E₃ => ((1 : ℝ), q.1, q.2.1, q.2.2))
      (by fun_prop) ha (show 0 < ((ε : ℤ) : ℝ) * a.2.1 l from hl) (hc _) fun b hb hbi =>
        ⟨zero_le_one, hb.1, fun x hx hxp => mem_domain_of_coords (u := b.1 • b.2.1)
          (v := b.2.2) ?_ hxp (hball hb.2.2.1) ?_ rfl fun h => ?_⟩
    · rw [hx]
      exact PairPiece.coords_ofPolar (i := i) (s := .first) rfl hbi
    · have := hb.2.2.2.1
      rw [extChartAt_target] at this
      exact this.1
    · exact ⟨h ▸ hb.2.2.2.2.2.symm, h ▸ hb.2.2.2.2.1⟩
  | second x₀ =>
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.2.1
    set i : PairPiece M := .single .second x₀ l ε (1 + |a.2.2 0|) with hi
    refine i.exists_lift_of_polar he (κ := fun q : ℝ × E₃ × E₃ => ((1 : ℝ), q.1, q.2.1, q.2.2))
      (by fun_prop) ha (show 0 < ((ε : ℤ) : ℝ) * a.2.1 l from hl) (hc _) fun b hb hbi =>
        ⟨zero_le_one, hb.1, fun x hx hxp => mem_domain_of_coords (u := b.2.2)
          (v := b.1 • b.2.1) ?_ hxp ?_ (hball hb.2.2.1) rfl fun h => ?_⟩
    · rw [hx]
      exact PairPiece.coords_ofPolar (i := i) (s := .second) rfl hbi
    · have := hb.2.2.2.1
      rw [extChartAt_target] at this
      exact this.1
    · exact ⟨h ▸ hb.2.2.2.2.2, h ▸ hb.2.2.2.2.1⟩
  | both =>
    obtain ⟨k, ε', hk⟩ := exists_sign_mul_pos ha.2.2.1
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.2.2.2.1
    set i : PairPiece M := .double .diagonal k ε' l ε with hi
    refine i.exists_lift_of_polar he
      (κ := fun q : ℝ × ℝ × E₃ × E₃ => (q.1, q.2.1, q.2.2.2, q.2.2.1)) (by fun_prop) ha ⟨hl, hk⟩
      trivial fun b hb hbi => ⟨hb.1, hb.2.1, fun x hx hxp => mem_domain_of_coords
        (u := b.1 • b.2.2.1) (v := b.1 • (b.2.2.1 + b.2.1 • b.2.2.2)) ?_ hxp
          (hball hb.2.2.2.2.2.1) (hball hb.2.2.2.2.2.2) rfl fun _ => ?_⟩
    · rw [hx, smul_add]
      exact PairPiece.coords_double_ofPolar hbi
    · obtain ⟨h1, h2⟩ := vectors_double_ofPolar hbi hx
      show normalVector k ε' x.2.1 + polarVector l ε x.1.1 ≠ 0
      rw [h1, h2, ← smul_add]
      exact smul_ne_zero (inv_ne_zero hbi.2.ne') hb.2.2.2.2.1
  | faster =>
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.2.2.1
    obtain ⟨k, ε', hk⟩ := exists_sign_mul_pos ha.2.2.2.1
    set i : PairPiece M := .double .first k ε' l ε with hi
    refine i.exists_lift_of_polar he (κ := fun q : ℝ × ℝ × E₃ × E₃ => q) contDiff_id ha ⟨hl, hk⟩
      trivial fun b hb hbi => ⟨hb.1, hb.2.1, fun x hx hxp => mem_domain_of_coords
        (u := (b.1 * b.2.1) • b.2.2.1) (v := b.1 • b.2.2.2) ?_ hxp
          (hball hb.2.2.2.2.2.1) (hball hb.2.2.2.2.2.2) rfl fun _ => ?_⟩
    · rw [hx, mul_smul]
      exact PairPiece.coords_double_ofPolar hbi
    · obtain ⟨h1, h2⟩ := vectors_double_ofPolar hbi hx
      show normalVector k ε' x.2.1 ≠ polarVector l ε x.1.1
      rw [h1, h2]
      exact fun h => hb.2.2.2.2.1 (smul_right_injective _ (inv_ne_zero hbi.2.ne') h).symm
  | slower =>
    obtain ⟨l, ε, hl⟩ := exists_sign_mul_pos ha.2.2.1
    obtain ⟨k, ε', hk⟩ := exists_sign_mul_pos ha.2.2.2.1
    set i : PairPiece M := .double .second k ε' l ε with hi
    refine i.exists_lift_of_polar he (κ := fun q : ℝ × ℝ × E₃ × E₃ => q) contDiff_id ha ⟨hl, hk⟩
      trivial fun b hb hbi => ⟨hb.1, hb.2.1, fun x hx hxp => mem_domain_of_coords
        (u := b.1 • b.2.2.2) (v := (b.1 * b.2.1) • b.2.2.1) ?_ hxp
          (hball hb.2.2.2.2.2.2) (hball hb.2.2.2.2.2.1) rfl fun _ => ?_⟩
    · rw [hx, mul_smul]
      exact PairPiece.coords_double_ofPolar hbi
    · obtain ⟨h1, h2⟩ := vectors_double_ofPolar hbi hx
      show normalVector k ε' x.2.1 ≠ polarVector l ε x.1.1
      rw [h1, h2]
      exact fun h => hb.2.2.2.2.1 (smul_right_injective _ (inv_ne_zero hbi.2.ne') h).symm

end PairPolar

end Manifold
