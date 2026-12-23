import Canon.Lemmas.SingularHomology.CellAttachment

/-!
# Local homology of a cell and invariance of dimension

Let `Ψ` be a continuous map from the closed unit ball of `ℝⁿ` into a space, injective and open
on the open unit ball.  The relative homology of the image `P` of the open ball modulo `P` minus
the centre `Ψ 0` is free of rank one in degree `n` and vanishes in the other degrees.  By
excision this homology depends only on a neighbourhood of the centre, and so an open subset of
`ℝᵏ` cannot contain such a cell, with the cell open in it, unless `n = k`.

## Main results

* `Metric.exists_homotopyEquiv_annulus_ball_diff_zero`: the inclusion of the half-open annulus
  `1/2 ≤ ‖x‖ < 1` in the open unit ball with the origin removed is a homotopy equivalence.
* `AlgebraicTopology.relativeHomology.isIso_map_cell_diff_zero`: the inclusion of the pair (open
  cell, half-open annulus) into the pair (open cell, cell minus its centre) induces isomorphisms
  on relative homology.
* `AlgebraicTopology.relativeHomology.isZero_cell_diff_zero` and
  `AlgebraicTopology.relativeHomology.not_isZero_cell_diff_zero`: the local homology of a cell at
  its centre vanishes outside the dimension of the cell, and does not vanish in that dimension.
* `AlgebraicTopology.eq_of_injective_of_isOpenMap_ball`: **invariance of dimension**, for a
  continuous map from the closed unit ball of `ℝᵐ` to `ℝᵏ` that is injective and open on the
  open ball: then `m = k`.
-/

open CategoryTheory Limits Set Metric

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space the inclusion of the half-open annulus `1/2 ≤ ‖x‖ < 1` in the open
unit ball with the origin removed is a homotopy equivalence: the map which pushes the points of
norm less than `1/2` radially onto the sphere of radius `1/2` is an inverse, and the segments
from its values to the points stay in the punctured ball. -/
theorem exists_homotopyEquiv_annulus_ball_diff_zero :
    ∃ e : ContinuousMap.HomotopyEquiv ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} ↥(ball (0 : E) 1 \ {0}),
      ∀ x, (e x : E) = x := by
  have hpos : ∀ y : ↥(ball (0 : E) 1 \ {0}), 0 < ‖(y : E)‖ := fun y => norm_pos_iff.2 y.2.2
  have hlt : ∀ y : ↥(ball (0 : E) 1 \ {0}), ‖(y : E)‖ < 1 := fun y =>
    mem_ball_zero_iff.1 y.2.1
  have hn : ∀ y : ↥(ball (0 : E) 1 \ {0}), 2 * ‖(y : E)‖ ≠ 0 := fun y =>
    (mul_pos two_pos (hpos y)).ne'
  -- the stretching factor
  have hc1 : ∀ y : ↥(ball (0 : E) 1 \ {0}), 1 ≤ max 1 (2 * ‖(y : E)‖)⁻¹ := fun y =>
    le_max_left _ _
  have hcy : ∀ y : ↥(ball (0 : E) 1 \ {0}),
      max 1 (2 * ‖(y : E)‖)⁻¹ * ‖(y : E)‖ = max ‖(y : E)‖ 2⁻¹ := fun y => by
    rw [max_mul_of_nonneg _ _ (hpos y).le, one_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ (hpos y).ne', mul_one]
  have him : ∀ x : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, (x : E) ∈ ball (0 : E) 1 \ {0} := fun x =>
    ⟨mem_ball_zero_iff.2 x.2.2, norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) x.2.1)⟩
  let i : C(↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, ↥(ball (0 : E) 1 \ {0})) :=
    ⟨fun x => ⟨x.1, him x⟩, continuous_subtype_val.subtype_mk him⟩
  have hrm : ∀ y : ↥(ball (0 : E) 1 \ {0}),
      max 1 (2 * ‖(y : E)‖)⁻¹ • (y : E) ∈ {x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} := fun y => by
    change (2 : ℝ)⁻¹ ≤ ‖_‖ ∧ ‖_‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hc1 y)), hcy y]
    exact ⟨le_max_right _ _, max_lt (hlt y) (by norm_num)⟩
  have hcc : Continuous fun y : ↥(ball (0 : E) 1 \ {0}) => max 1 (2 * ‖(y : E)‖)⁻¹ :=
    continuous_const.max
      ((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).inv₀ hn)
  let r : C(↥(ball (0 : E) 1 \ {0}), ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}) :=
    ⟨fun y => ⟨max 1 (2 * ‖(y : E)‖)⁻¹ • (y : E), hrm y⟩,
      (hcc.smul continuous_subtype_val).subtype_mk hrm⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x
    have h1 : (2 * ‖(x : E)‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [x.2.1])
    change max 1 (2 * ‖(x : E)‖)⁻¹ • (x : E) = x
    rw [max_eq_left h1, one_smul]
  have hHm : ∀ p : unitInterval × ↥(ball (0 : E) 1 \ {0}),
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * max 1 (2 * ‖(p.2 : E)‖)⁻¹) • (p.2 : E) ∈
        ball (0 : E) 1 \ {0} := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hc := hc1 p.2
    have hs : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) * max 1 (2 * ‖(p.2 : E)‖)⁻¹ := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le, add_mul, mul_assoc, hcy p.2]
      calc (p.1 : ℝ) * ‖(p.2 : E)‖ + (1 - (p.1 : ℝ)) * max ‖(p.2 : E)‖ 2⁻¹
          ≤ (p.1 : ℝ) * max ‖(p.2 : E)‖ 2⁻¹ + (1 - (p.1 : ℝ)) * max ‖(p.2 : E)‖ 2⁻¹ := by
            gcongr
            exact le_max_left _ _
        _ = max ‖(p.2 : E)‖ 2⁻¹ := by ring
        _ < 1 := max_lt (hlt p.2) (by norm_num)
    · rw [mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hs.ne', p.2.2.2⟩
  have hHc : Continuous fun p : unitInterval × ↥(ball (0 : E) 1 \ {0}) =>
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * max 1 (2 * ‖(p.2 : E)‖)⁻¹) • (p.2 : E) :=
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hcc.comp continuous_snd))).smul (continuous_subtype_val.comp continuous_snd)
  let H : C(unitInterval × ↥(ball (0 : E) 1 \ {0}), ↥(ball (0 : E) 1 \ {0})) :=
    ⟨fun p => ⟨_, hHm p⟩, hHc.subtype_mk hHm⟩
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩, fun x => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    simp [H, i, r]
  · apply Subtype.ext
    simp [H]

end Metric

universe u v

namespace AlgebraicTopology

/-- A relatively open subset of the closed unit ball which lies in the open unit ball is open in
the ambient normed space. -/
theorem isOpen_image_val_of_subset_ball {E : Type*} [SeminormedAddCommGroup E]
    (U : Set (closedBall (0 : E) 1)) (hU : IsOpen U) (hUb : ∀ x ∈ U, ‖(x : E)‖ < 1) :
    IsOpen (Subtype.val '' U) := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have h : Subtype.val '' (Subtype.val ⁻¹' V : Set (closedBall (0 : E) 1)) = V ∩ ball 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, mem_ball_zero_iff.2 (hUb x hx)⟩
    · rintro ⟨hyV, hyb⟩
      exact ⟨⟨y, ball_subset_closedBall hyb⟩, hyV, rfl⟩
  rw [h]
  exact hV.inter isOpen_ball

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

section Cell

variable {n : ℕ} (Ψ : C(closedBall (0 : Fin n → ℝ) 1, Y))

/-- For a map `Ψ` from the closed unit ball which is injective on the open unit ball, the image
of the open ball with the origin removed is the image of the open ball with the image of the
origin removed. -/
theorem image_ball_diff_zero
    (hinj : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y) :
    Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} =
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} \
        {Ψ ⟨0, mem_closedBall_self zero_le_one⟩} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun h => hx0 ?_⟩
    have h1 := hinj x ⟨0, mem_closedBall_self zero_le_one⟩ (mem_ball_zero_iff.1 hx)
      (by simp) h
    rw [mem_singleton_iff, h1]
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, fun h => hy ?_⟩, rfl⟩
    rw [mem_singleton_iff]
    exact congrArg Ψ (Subtype.ext h)

/-- The inclusion of the pair (image of the open unit ball, image of the half-open annulus
`1/2 ≤ ‖x‖ < 1`) into the pair (image of the open unit ball, image of the open ball with the
origin removed) induces isomorphisms on relative homology, for a continuous map `Ψ` from the
closed unit ball which is injective and open on the open unit ball. -/
theorem relativeHomology.isIso_map_cell_diff_zero
    (hinj : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
    (hopen : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U)) (k : ℕ)
    (h : Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
    (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
    (hA : Set.MapsTo (ContinuousMap.id Y)
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}))
    (hB : Set.MapsTo (ContinuousMap.id Y)
      (Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}})) :
    IsIso (relativeHomology.map R (ContinuousMap.id Y) h h' hA hB k) := by
  obtain ⟨e4, he4⟩ := exists_homeomorph_image_of_subset_ball Ψ hinj hopen
    {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1} (fun y hy => mem_ball_zero_iff.2 hy.2)
  obtain ⟨e5, he5⟩ := exists_homeomorph_image_of_subset_ball Ψ hinj hopen
    (ball (0 : Fin n → ℝ) 1 \ {0}) sdiff_subset
  obtain ⟨e, he⟩ := exists_homotopyEquiv_annulus_ball_diff_zero (E := Fin n → ℝ)
  refine relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id Y) h h' hA hB
    (quasiIso_singularChainMap_restrictPair_id_self R hA)
    (quasiIso_singularChainMap_restrictPair_of_homeomorph R e e4 e5 (fun x => ?_) hB) k
  rw [he5, he4]
  exact congrArg Ψ (Subtype.ext (he x))

/-- **The local homology of a cell vanishes outside its dimension.**  Let `Ψ` be a continuous map
from the closed unit ball of `ℝⁿ` which is injective and open on the open unit ball.  The
relative homology of the image of the open ball modulo the image of the open ball with the origin
removed vanishes in every degree other than `n`. -/
theorem relativeHomology.isZero_cell_diff_zero
    (hinj : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
    (hopen : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U))
    (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}) {k : ℕ} (hk : k ≠ n) :
    IsZero (relativeHomology R (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) h' k) := by
  obtain ⟨η, hη⟩ := exists_continuousMap_closedBall_half n
  have h : Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} :=
    image_mono fun x hx => mem_ball_zero_iff.2 hx.2
  have hB : Set.MapsTo (ContinuousMap.id Y)
      (Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) :=
    image_mono fun x hx => ⟨mem_ball_zero_iff.2 hx.2,
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)⟩
  have := relativeHomology.isIso_map_cell_diff_zero R Ψ hinj hopen k h h' (mapsTo_id _) hB
  exact ((relativeHomology.cell R Ψ hinj hopen η hη h).1 k hk).of_iso
    (asIso (relativeHomology.map R (ContinuousMap.id Y) h h' (mapsTo_id _) hB k)).symm

/-- **The local homology of a cell in its dimension.**  Let `Ψ` be a continuous map from the
closed unit ball of `ℝⁿ` which is injective and open on the open unit ball.  Over a nontrivial
ring the relative homology of the image of the open ball modulo the image of the open ball with
the origin removed does not vanish in degree `n`. -/
theorem relativeHomology.not_isZero_cell_diff_zero [Nontrivial R]
    (hinj : ∀ x y : closedBall (0 : Fin n → ℝ) 1, ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(y : Fin n → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
    (hopen : ∀ U : Set (closedBall (0 : Fin n → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ '' U))
    (h' : Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1}) :
    ¬ IsZero (relativeHomology R (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) h' n) := by
  intro hz
  obtain ⟨η, hη⟩ := exists_continuousMap_closedBall_half n
  have h : Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}} ⊆
      Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1} :=
    image_mono fun x hx => mem_ball_zero_iff.2 hx.2
  have hB : Set.MapsTo (ContinuousMap.id Y)
      (Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 \ {0}}) :=
    image_mono fun x hx => ⟨mem_ball_zero_iff.2 hx.2,
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)⟩
  have := relativeHomology.isIso_map_cell_diff_zero R Ψ hinj hopen n h h' (mapsTo_id _) hB
  have hz' : IsZero (relativeHomology R (Ψ '' {x | (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1})
      (Ψ '' {x | (x : Fin n → ℝ) ∈ {y : Fin n → ℝ | 2⁻¹ ≤ ‖y‖ ∧ ‖y‖ < 1}}) h n) :=
    hz.of_iso (asIso (relativeHomology.map R (ContinuousMap.id Y) h h' (mapsTo_id _) hB n))
  have hsub := ModuleCat.isZero_iff_subsingleton.1 hz'
  have hbij := (relativeHomology.cell R Ψ hinj hopen η hη h).2
  exact zero_ne_one (hbij.1 (Subsingleton.elim _ _))

end Cell

/-- **Invariance of dimension.**  If a continuous map from the closed unit ball of `ℝᵐ` to `ℝᵏ`
is injective on the open unit ball and maps the open subsets of the open unit ball to open sets,
then `m = k`: the local homology of the image at the image of the centre is that of an `m`-cell,
and by excision it is that of a small round ball of `ℝᵏ`. -/
theorem eq_of_injective_of_isOpenMap_ball {m k : ℕ}
    (Ψ : C(closedBall (0 : Fin m → ℝ) 1, Fin k → ℝ))
    (hinj : ∀ x y : closedBall (0 : Fin m → ℝ) 1, ‖(x : Fin m → ℝ)‖ < 1 →
      ‖(y : Fin m → ℝ)‖ < 1 → Ψ x = Ψ y → x = y)
    (hopen : ∀ U : Set (closedBall (0 : Fin m → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin m → ℝ)‖ < 1) → IsOpen (Ψ '' U)) : m = k := by
  by_contra hmk
  have hPo : IsOpen (Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1}) :=
    hopen _ (isOpen_ball.preimage continuous_subtype_val) fun x hx => mem_ball_zero_iff.1 hx
  have hy0 : Ψ ⟨0, mem_closedBall_self zero_le_one⟩ ∈
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, rfl⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hPo _ hy0
  -- the round ball of radius `ε` about the centre, as a cell of dimension `k`
  let Φ : C(closedBall (0 : Fin k → ℝ) 1, Fin k → ℝ) :=
    ⟨fun x => Ψ ⟨0, mem_closedBall_self zero_le_one⟩ + ε • (x : Fin k → ℝ), by fun_prop⟩
  have hΦinj : ∀ x y : closedBall (0 : Fin k → ℝ) 1, ‖(x : Fin k → ℝ)‖ < 1 →
      ‖(y : Fin k → ℝ)‖ < 1 → Φ x = Φ y → x = y := by
    intro x y _ _ hxy
    exact Subtype.ext (smul_right_injective _ hε.ne' (add_left_cancel hxy))
  have hΦopen : ∀ U : Set (closedBall (0 : Fin k → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin k → ℝ)‖ < 1) → IsOpen (Φ '' U) := by
    intro U hU hUb
    have h1 : Φ '' U = (fun y : Fin k → ℝ => Ψ ⟨0, mem_closedBall_self zero_le_one⟩ + ε • y) ''
        (Subtype.val '' U) := by
      rw [image_image]
      rfl
    rw [h1]
    exact ((Homeomorph.smulOfNeZero ε hε.ne').trans (Homeomorph.addLeft _)).isOpenMap _
      (isOpen_image_val_of_subset_ball U hU hUb)
  have hΦ0 : Φ ⟨0, mem_closedBall_self zero_le_one⟩ =
      Ψ ⟨0, mem_closedBall_self zero_le_one⟩ := by
    change Ψ ⟨0, mem_closedBall_self zero_le_one⟩ + ε • (0 : Fin k → ℝ) = _
    rw [smul_zero, add_zero]
  have hΦP : Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1} ⊆
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} := by
    rintro _ ⟨x, hx, rfl⟩
    refine hεP ?_
    rw [mem_ball_iff_norm]
    change ‖Ψ ⟨0, mem_closedBall_self zero_le_one⟩ + ε • (x : Fin k → ℝ) -
      Ψ ⟨0, mem_closedBall_self zero_le_one⟩‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hx)
  have hΦo : IsOpen (Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1}) :=
    hΦopen _ (isOpen_ball.preimage continuous_subtype_val) fun x hx => mem_ball_zero_iff.1 hx
  have h' : Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} := image_mono fun x hx => hx.1
  have hk' : Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1 \ {0}} ⊆
      Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1} := image_mono fun x hx => hx.1
  have hzero := relativeHomology.isZero_cell_diff_zero ℤ Φ hΦinj hΦopen hk' hmk
  have hne := relativeHomology.not_isZero_cell_diff_zero ℤ Ψ hinj hopen h'
  -- excision of the complement of the round ball
  have hAeq : Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1} =
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} \
        (Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} \
          Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1}) := by
    ext y
    constructor
    · intro hy
      exact ⟨hΦP hy, fun h => h.2 hy⟩
    · rintro ⟨hyP, hy⟩
      exact by_contra fun h => hy ⟨hyP, h⟩
  have hBeq : Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1 \ {0}} =
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1 \ {0}} \
        (Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} \
          Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1}) := by
    rw [image_ball_diff_zero Φ hΦinj, image_ball_diff_zero Ψ hinj, hΦ0]
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      exact ⟨⟨hΦP hy, hy0⟩, fun h => h.2 hy⟩
    · rintro ⟨⟨hyP, hy0⟩, hy⟩
      exact ⟨by_contra fun h => hy ⟨hyP, h⟩, hy0⟩
  have hZO : closure (Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} \
        Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1}) ∩
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} ⊆
        {Ψ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ := by
    rintro y ⟨hy, -⟩ hy0
    have h1 : y ∈ (Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1})ᶜ :=
      closure_minimal (fun z hz => hz.2) hΦo.isClosed_compl hy
    refine h1 ?_
    rw [mem_singleton_iff.1 hy0, ← hΦ0]
    exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, rfl⟩
  have hOB : {Ψ ⟨0, mem_closedBall_self zero_le_one⟩}ᶜ ∩
      Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1} ⊆
        Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1 \ {0}} := by
    rw [image_ball_diff_zero Ψ hinj]
    rintro y ⟨hy0, hy⟩
    exact ⟨hy, hy0⟩
  have hB : Set.MapsTo (ContinuousMap.id (Fin k → ℝ))
      (Φ '' {x | (x : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1 \ {0}})
      (Ψ '' {x | (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1 \ {0}}) := by
    intro y hy
    rw [hBeq] at hy
    exact hy.1
  have := relativeHomology.isIso_map_excision' ℤ h' hk' hAeq hBeq isOpen_compl_singleton hZO hOB
    hΦP hB m
  exact hne (hzero.of_iso
    (asIso (relativeHomology.map ℤ (ContinuousMap.id (Fin k → ℝ)) hk' h' hΦP hB m)).symm)

/-- **Invariance of dimension, for charts.**  Let `ψ'` and `ψ` be charts of cells of dimensions
`m` and `k` in a space: bijections from the open unit balls onto their images, continuous with
continuous inverses (`ψ'` continuous on the closed ball).  If the `m`-cell lies in the `k`-cell,
the `k`-cell lies in a set `A`, and the `m`-cell is relatively open in `A`, then `m = k`. -/
theorem eq_of_image_ball_subset_image_ball {X : Type*} [TopologicalSpace X] {m k : ℕ}
    (ψ' : PartialEquiv (Fin m → ℝ) X) (ψ : PartialEquiv (Fin k → ℝ) X)
    (hs' : ψ'.source = ball 0 1) (hs : ψ.source = ball 0 1)
    (hc' : ContinuousOn ψ' (closedBall 0 1)) (hc : ContinuousOn ψ (ball 0 1))
    (hcs' : ContinuousOn ψ'.symm ψ'.target) (hcs : ContinuousOn ψ.symm ψ.target)
    (A O : Set X) (hO : IsOpen O) (hOA : O ∩ A = ψ' '' ball 0 1)
    (hsub : ψ' '' ball 0 1 ⊆ ψ '' ball 0 1) (hA : ψ '' ball 0 1 ⊆ A) : m = k := by
  have ht' : ψ'.target = ψ' '' ball 0 1 := by rw [← hs', ψ'.image_source_eq_target]
  have ht : ψ.target = ψ '' ball 0 1 := by rw [← hs, ψ.image_source_eq_target]
  have hhalf : ∀ x : closedBall (0 : Fin m → ℝ) 1,
      (2 : ℝ)⁻¹ • (x : Fin m → ℝ) ∈ ball (0 : Fin m → ℝ) 1 := by
    intro x
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := mem_closedBall_zero_iff.1 x.2
    linarith
  have hmem : ∀ x : closedBall (0 : Fin m → ℝ) 1,
      ψ' ((2 : ℝ)⁻¹ • (x : Fin m → ℝ)) ∈ ψ.target := fun x => by
    rw [ht]
    exact hsub (mem_image_of_mem _ (hhalf x))
  have hg : Continuous fun x : closedBall (0 : Fin m → ℝ) 1 =>
      ψ' ((2 : ℝ)⁻¹ • (x : Fin m → ℝ)) :=
    hc'.comp_continuous
      (show Continuous fun x : closedBall (0 : Fin m → ℝ) 1 => (2 : ℝ)⁻¹ • (x : Fin m → ℝ) by
        fun_prop)
      fun x => ball_subset_closedBall (hhalf x)
  -- the transition map, on the ball of radius `1/2`
  let Ψ : C(closedBall (0 : Fin m → ℝ) 1, Fin k → ℝ) :=
    ⟨fun x => ψ.symm (ψ' ((2 : ℝ)⁻¹ • (x : Fin m → ℝ))), hcs.comp_continuous hg hmem⟩
  refine eq_of_injective_of_isOpenMap_ball Ψ ?_ ?_
  · intro x y _ _ hxy
    have h1 : ψ' ((2 : ℝ)⁻¹ • (x : Fin m → ℝ)) = ψ' ((2 : ℝ)⁻¹ • (y : Fin m → ℝ)) :=
      ψ.symm.injOn (hmem x) (hmem y) hxy
    have h2 := ψ'.injOn (hs' ▸ hhalf x) (hs' ▸ hhalf y) h1
    exact Subtype.ext (smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h2)
  · intro U hU hUb
    have hV := isOpen_image_val_of_subset_ball U hU hUb
    have hW : IsOpen ((fun y : Fin m → ℝ => (2 : ℝ)⁻¹ • y) '' (Subtype.val '' U)) :=
      (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num)).isOpenMap _ hV
    have hWb : (fun y : Fin m → ℝ => (2 : ℝ)⁻¹ • y) '' (Subtype.val '' U) ⊆ ball 0 1 := by
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact hhalf x
    obtain ⟨O₁, hO₁, hO₁eq⟩ := (_root_.continuousOn_iff'.1 hcs') _ hW
    have h1 : ψ' '' ((fun y : Fin m → ℝ => (2 : ℝ)⁻¹ • y) '' (Subtype.val '' U)) =
        O₁ ∩ O ∩ A := by
      rw [ψ'.image_eq_target_inter_inv_preimage (hs' ▸ hWb), inter_comm, hO₁eq, ht', ← hOA,
        inter_assoc]
    have h2 : Ψ '' U = ψ.symm '' (O₁ ∩ O ∩ A) := by
      rw [← h1, image_image, image_image, image_image]
      rfl
    have h3 : O₁ ∩ O ∩ A ⊆ ψ.target := by
      rw [← h1, ht]
      exact (image_mono hWb).trans hsub
    rw [h2, ψ.symm_image_eq_source_inter_preimage h3, hs]
    have h4 : ball (0 : Fin k → ℝ) 1 ∩ ψ ⁻¹' (O₁ ∩ O ∩ A) =
        ball (0 : Fin k → ℝ) 1 ∩ ψ ⁻¹' (O₁ ∩ O) := by
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨hy, hy'.1⟩
      · rintro ⟨hy, hy'⟩
        exact ⟨hy, hy', hA (mem_image_of_mem _ hy)⟩
    rw [h4]
    exact hc.isOpen_inter_preimage isOpen_ball (hO₁.inter hO)

end AlgebraicTopology
