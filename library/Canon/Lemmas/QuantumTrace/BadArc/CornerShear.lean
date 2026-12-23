/-
The twisted corner arc at a boundary puncture both of whose boundary rays lie on one boundary
edge: it is a multiple of the corner arc, and with equal states it is invertible modulo the bad
arcs.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerBand
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange
import Canon.Lemmas.QuantumTrace.Lead.StatedStack
import Canon.Lemmas.QuantumTrace.Lead.TransverseChart
import Canon.Lemmas.Skein.BigonLevelShear
import Canon.Lemmas.Skein.BigonLevels
import Canon.Lemmas.Skein.BigonOqSL2

/-!
# The twisted corner arc at a puncture on one boundary edge

Let `ψ` be an orientation-preserving chart of an oriented surface `S` at a boundary puncture
(`Skein.IsOrientedCorner`).  When the boundary ray which leaves the puncture and the boundary
ray which arrives at it lie on one boundary edge, the bigon around the puncture does not embed
in `S` as a marked surface, and the heights of the two ends of an arc around the puncture
cannot be exchanged by an isotopy.  The arc which plays the role of the corner arc in the
products of arcs around the puncture is then the *twisted* corner arc, whose end on the ray
which leaves the puncture is the higher one (`Skein.IsOrientedCorner.isTangleParam_arch_return`).

Let the arriving end `ψ (0, 1)` and a point of the leaving ray lie in one chart of the boundary,
the arriving end at `(0, -1)`: on the boundary edge, the arriving end comes after the point of
the leaving ray.  The height exchange relations in this chart give:

* the twisted corner arc with the states `-`, `+` is `q` times the corner arc with the same
  states, `q = r²`, so it lies in the ideal of bad arcs;
* the image of two parallel arcs of the bigon under the shear by a left gauge
  (`Skein.Bigon.exists_linearMap_shear`) is a multiple of a product of two twisted arcs, so the
  relation `a d = 1 + q⁻² c b` among the arcs of the bigon shows that the twisted corner arc
  with the states `+`, `+` has a right inverse modulo the bad arcs.

## Main statements

* `Skein.Bigon.exists_mk_shear_levelTangle_eq`: the shear of two parallel arcs of the bigon
  whose inner ends lie in one chart of the boundary is a multiple of a product of two arcs.
* `Skein.IsOrientedCorner.mk_arcTangle_arch_return_eq_smul`,
  `Skein.IsOrientedCorner.mk_arcTangle_arch_return_mem_badArcIdeal`: the twisted corner arc with
  the states `-`, `+` is `q` times the corner arc, a bad arc.
* `Skein.IsOrientedCorner.exists_mk_arcTangle_arch_return_mul_smul_sub_one_mem`,
  `Skein.IsOrientedCorner.exists_mk_arcTangle_arch_return_mul_sub_one_mem`: the twisted corner
  arc with the states `+`, `+` has a right inverse modulo the bad arcs, a multiple of an arc
  around the puncture with the states `-`, `-`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open PuncturedHalfPlane CornerStrip

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

namespace Bigon

variable {P : Set (Icc (0 : ℝ) 1 × ℝ)} {P' : Set S} {j : Icc (0 : ℝ) 1 × ℝ → S}

/-- Two parallel bands of the bigon with the heights `0` and `1` on both edges have their left
points above their right points after a lift by `4`. -/
theorem isLeftAbove_levelBand_flat₂ (y : Fin 2 → ℝ) :
    IsLeftAbove (bandSystemSet (fun i : Fin 0 => i.elim0) (levelBand y ![0, 1] ![0, 1])) 4 := by
  intro p hp q hq _ _
  obtain ⟨i, -, hi⟩ := (mem_bandSystemSet_levelBand _ _ _ _ _).1 hp
  obtain ⟨k, -, hk⟩ := (mem_bandSystemSet_levelBand _ _ _ _ _).1 hq
  have hi' := abs_le.1 hi
  have hk' := abs_le.1 hk
  fin_cases i <;> fin_cases k <;> simp at hi' hk' <;> linarith

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The shear of two parallel arcs whose inner ends lie in one chart of the boundary.**  Let
`j` be a smooth injective orientation-preserving map of the bigon into the oriented surface `S`
which sends boundary points to boundary points, and let two parallel arcs of the bigon lie at
the levels `y 0` and `y 1`, the second above the first on both edges.  Suppose that the image of
the right end of the upper arc and the image of the left end of the lower arc are the boundary
points `(0, -1)` and `(0, 1)` of one orientation-preserving chart of `S` at the boundary.  Then
the class of the image of the two arcs under the shear by the linear left gauge of weight `4`,
with the states `a₁`, `m₁` on the upper arc and `a₀`, `m₀` on the lower arc, the left state
first, is a multiple of the product of the class of the vertical band over the image of the
upper arc with heights going down from `1` to `0` and the class of the vertical band over the
image of the lower arc with heights going down from `-3` to `-4`: the multiple is `q⁻¹` if
`m₁ = a₀` and `q` if `m₁ = +` and `a₀ = -`, for `q = r²`.  This is the height exchange of the two inner ends. -/
theorem exists_mk_shear_levelTangle_eq [T2Space S]
    (hj : IsMarkedEmbedding orientation o P P' j)
    {y : Fin 2 → ℝ} (hy : Function.Injective y) {χ : EuclideanHalfSpace 2 → S}
    (hχ : IsOrientedHalfDisc o χ) (ha : j (path (y 1) 1) = χ (halfPlanePt 0 (-1)))
    (hb : j (path (y 0) 0) = χ (halfPlanePt 0 1))
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => j (path (y 1) t)) (fun t => 1 + (0 - 1) * t)
        (1 / 4))) :
    ∃ h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => j (path (y 0) t)) (fun t => -3 + (0 - 1) * t)
        (1 / 4)), ∀ a₀ a₁ m₀ m₁ : ℤˣ,
      (m₁ = a₀ → StatedSkein.mk o R r
          ((levelTangle y ![0, 1] ![0, 1] hy separated_flat₂ separated_flat₂
            (endLabels ![a₀, a₁] ![m₀, m₁])).shear hj (isLeftGauge_linear 4).contMDiff
            ((isLeftGauge_linear 4).isShearable j (isLeftAbove_levelBand_flat₂ y))) =
        (((r ^ 2)⁻¹ : Rˣ) : R) •
          (StatedSkein.mk o R r (arcTangle h₁ a₁ m₁) *
            StatedSkein.mk o R r (arcTangle h₀ a₀ m₀))) ∧
      (m₁ = 1 → a₀ = -1 → StatedSkein.mk o R r
          ((levelTangle y ![0, 1] ![0, 1] hy separated_flat₂ separated_flat₂
            (endLabels ![a₀, a₁] ![m₀, m₁])).shear hj (isLeftGauge_linear 4).contMDiff
            ((isLeftGauge_linear 4).isShearable j (isLeftAbove_levelBand_flat₂ y))) =
        ((r ^ 2 : Rˣ) : R) •
          (StatedSkein.mk o R r (arcTangle h₁ a₁ m₁) *
            StatedSkein.mk o R r (arcTangle h₀ a₀ m₀))) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hemem : ∀ e : Bool, endParam e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> assumption
  -- the two curves, the heights after the shear, the heights after the exchange
  have hZ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun k =>
      verticalBand (fun t => j (path (y k) t))
        (fun t => (![0, 1] : Fin 2 → ℝ) k + ((![0, 1] : Fin 2 → ℝ) k - (![0, 1] : Fin 2 → ℝ) k) * t
          + 4 * (1 - t)) (1 / 4)) :=
    isTangleParam_shear_levelBand hj hy separated_flat₂ separated_flat₂
      (isLeftAbove_levelBand_flat₂ y)
  have hγ : ∀ k : Fin 2, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => j (path (y k) t)) (Icc 0 1) :=
    fun k => contMDiffOn_comp_path hj (y k)
  have hγ' : ∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => j (path (y k) t)) (Icc 0 1) t ≠ 0 :=
    fun k t ht => mfderivWithin_comp_path_ne_zero hj (y k) ht
  have hinj : ∀ k k' : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      j (path (y k) t) = j (path (y k') t') → k = k' ∧ t = t' := fun k k' t ht t' ht' e =>
    ⟨hy (comp_path_eq hj ht ht' e).1, (comp_path_eq hj ht ht' e).2⟩
  have hη : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun t : ℝ => (![0, 1] : Fin 2 → ℝ) k +
      ((![0, 1] : Fin 2 → ℝ) k - (![0, 1] : Fin 2 → ℝ) k) * t + 4 * (1 - t)) (Icc 0 1) :=
    fun k => by fun_prop
  have hη' : ∀ k : Fin 2, ContDiffOn ℝ ∞
      (fun t : ℝ => (![-3, 1] : Fin 2 → ℝ) k + (0 - 1) * t) (Icc 0 1) := fun k => by fun_prop
  have hbd : ∀ k : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
      (j (path (y k) t) ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) :=
    fun k t ht => comp_path_mem_boundary_iff hj (y k) ht
  have hZ' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun k =>
      verticalBand (fun t => j (path (y k) t))
        (fun t => (![-3, 1] : Fin 2 → ℝ) k + (0 - 1) * t) (1 / 4)) := by
    refine isTangleParam_verticalBand_of_ends (by norm_num) hγ hγ' hη' hinj hbd
      (fun p => (hbd p.1 _ (hemem p.2)).2 (endParam_mem p.2)) ?_
    rintro ⟨k, e⟩ ⟨k', e'⟩ hne -
    fin_cases k <;> fin_cases k' <;> cases e <;> cases e' <;> simp [endParam] at hne ⊢ <;>
      norm_num
  -- the height exchange of the right end of the upper arc and the left end of the lower one
  have key : ∀ σ : Fin 2 → Bool → ℤˣ,
      (σ 1 true = σ 0 false → StatedSkein.mk o R r (StatedTangle.ofParam hZ σ) =
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam hZ' σ)) ∧
      (σ 1 true = 1 → σ 0 false = -1 → StatedSkein.mk o R r (StatedTangle.ofParam hZ σ) =
        ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam hZ' σ)) := by
    intro σ
    have hx := StatedSkein.mk_verticalBand_heightExchange o R r (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4) hγ hγ' hη hη' hinj hZ hZ' σ (a := (1, true))
      (b := (0, false)) (by simp) hχ ha hb (isTransverseEnd_comp_path hj (y 1) true)
      (isTransverseEnd_comp_path hj (y 0) false) ?_ ?_ ?_
    · exact ⟨hx.1, hx.2.1⟩
    · simp [endParam]
    · rintro ⟨k, e⟩ -
      fin_cases k <;> cases e <;> simp [endParam]
    · rintro ⟨k, e⟩ ⟨k', e'⟩ -
      fin_cases k <;> fin_cases k' <;> cases e <;> cases e' <;>
        simp [endParam, Equiv.swap_apply_def] <;> norm_num
  -- after the exchange the upper arc lies above the lower one: a product
  have h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun k : Fin 1 => verticalBand (fun t => j (path (y k.castSucc) t))
        (fun t => (![-3, 1] : Fin 2 → ℝ) k.castSucc + (0 - 1) * t) (1 / 4)) :=
    hZ'.reindex (e := id) Function.injective_id (Fin.castSucc_injective 1)
  have hpeel : ∀ σ : Fin 2 → Bool → ℤˣ, StatedSkein.mk o R r (StatedTangle.ofParam hZ' σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam h₁ fun _ : Fin 1 => σ (Fin.last 1)) *
        StatedSkein.mk o R r (StatedTangle.ofParam h₂ fun k : Fin 1 => σ k.castSucc) := by
    intro σ
    refine mk_ofParam_verticalBand_eq_mul o R r (by norm_num : (0 : ℝ) < 1 / 4)
      (fun k => (hη' k).continuousOn) hZ' h₁ h₂ σ ?_
    intro k τ hτ τ' hτ'
    obtain rfl : k = 0 := Subsingleton.elim _ _
    have e0 : (![-3, 1] : Fin 2 → ℝ) (Fin.castSucc (0 : Fin 1)) = -3 := rfl
    have e1 : (![-3, 1] : Fin 2 → ℝ) (Fin.last 1) = 1 := rfl
    rw [e0, e1]
    linarith [hτ.1, hτ'.2]
  have hlow₂ : (fun k : Fin 1 => verticalBand (fun t => j (path (y k.castSucc) t))
      (fun t => (![-3, 1] : Fin 2 → ℝ) k.castSucc + (0 - 1) * t) (1 / 4)) =
      fun _ : Fin 1 => verticalBand (fun t => j (path (y 0) t))
        (fun t => -3 + (0 - 1) * t) (1 / 4) := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  refine ⟨hlow₂ ▸ h₂, ?_⟩
  have hband : ∀ a m₀ : ℤˣ, StatedSkein.mk o R r
      (StatedTangle.ofParam h₂ fun _ : Fin 1 => fun e => bif e then m₀ else a) =
        StatedSkein.mk o R r (arcTangle (hlow₂ ▸ h₂) a m₀) := fun a m₀ =>
    congrArg _ (Subtype.ext (Prod.ext (congrArg (bandSystemSet _) hlow₂)
      (congrArg (fun b : Fin 1 → ℝ × ℝ → S × ℝ =>
        bandEnds b fun _ e => bif e then m₀ else a) hlow₂)))
  intro a₀ a₁ m₀ m₁
  have hlow : (fun k : Fin 1 => endLabels ![a₀, a₁] ![m₀, m₁] k.castSucc) =
      fun _ : Fin 1 => fun e => bif e then m₀ else a₀ := by
    funext k e
    obtain rfl : k = 0 := Subsingleton.elim _ _
    cases e <;> rfl
  have hsh := shear_levelTangle hj hy separated_flat₂ separated_flat₂
    (endLabels ![a₀, a₁] ![m₀, m₁]) (isLeftAbove_levelBand_flat₂ y) hZ
  have hp := hpeel (endLabels ![a₀, a₁] ![m₀, m₁])
  rw [hlow] at hp
  rw [hsh]
  constructor
  · intro h
    rw [(key (endLabels ![a₀, a₁] ![m₀, m₁])).1 h, hp]
    exact congrArg _ (congrArg _ (hband _ _))
  · intro h h'
    rw [(key (endLabels ![a₀, a₁] ![m₀, m₁])).2 h h', hp]
    exact congrArg _ (congrArg _ (hband _ _))

end Bigon

namespace CornerStrip

/-- The left end of the straight path across the bigon at the level `y` goes to the boundary
point `(0, -2 ρ(y))` of the half-plane. -/
theorem bigonCorner_path_zero (y : ℝ) :
    bigonCorner (Bigon.path y 0) = halfPlanePt 0 (-(2 * radius y)) := by
  have h0 : ((Bigon.path y 0).1 : ℝ) = 0 := Bigon.path_fst_coe y (left_mem_Icc.2 zero_le_one)
  refine ext_val ?_ ?_
  · rw [bigonCorner_val_zero, h0, halfPlanePt_val_zero]
    simp
  · rw [bigonCorner_val_one, h0, halfPlanePt_val_one]
    change (2 * (0 : ℝ) - 1) * (2 * radius y) = -(2 * radius y)
    ring

end CornerStrip

variable [T2Space S] {ψ χ₀ χ₁ : EuclideanHalfSpace 2 → S} (R : Type*) [CommRing R] (r : Rˣ)

/-- **The twisted corner arc with the states `-`, `+` is a multiple of the corner arc.**  Let
`ψ` be an orientation-preserving chart of the oriented surface `S` at a boundary puncture, and
let its boundary points `ψ (0, 1)` and `ψ (0, -1)` be the boundary points `(0, -1)` and `(0, 1)`
of one orientation-preserving chart of `S` at the boundary: the two boundary rays at the
puncture lie on one boundary edge, on which the arriving end comes after the leaving end.  Then
the class of the vertical ribbon over the standard curve around the puncture with heights going
down from `1` to `0`, with the state `-` on the ray which leaves the puncture and the state `+`
on the ray which arrives at it, is `q` times the class of the corner arc with the same states,
`q = r²`: the height exchange of its two ends. -/
theorem IsOrientedCorner.mk_arcTangle_arch_return_eq_smul (hψ : IsOrientedCorner o ψ)
    (hχ₀ : IsOrientedHalfDisc o χ₀) (h₀ : ψ (halfPlanePt 0 1) = χ₀ (halfPlanePt 0 (-1)))
    (h₀' : ψ (halfPlanePt 0 (-1)) = χ₀ (halfPlanePt 0 1)) :
    StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return (-1) 1) =
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch (-1) 1) := by
  have hcurve := VerticalArcTangle.contMDiffOn_curve hψ.isTangleParam_arch
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (fun t => ψ (arch (fun t => 2 * t - 1) t)) (Icc 0 1) t ≠ 0 := fun t ht =>
    VerticalArcTangle.mfderivWithin_curve_ne_zero hψ.isTangleParam_arch ht
  have key := StatedSkein.mk_verticalBand_heightExchange o R r (m := 1)
    (γ := fun _ t => ψ (arch (fun t => 2 * t - 1) t))
    (η := fun _ t => 1 + (0 - 1) * t) (η' := fun _ t => t) (ρ := 1 / 4) (ρ' := 1 / 4)
    (by norm_num) (by norm_num) (fun _ => hcurve) (fun _ t ht => hderiv t ht)
    (fun _ => by fun_prop) (fun _ => contDiffOn_id)
    (fun j j' t ht t' ht' e => ⟨Subsingleton.elim j j', hψ.injOn_arch ht ht' e⟩)
    hψ.isTangleParam_arch_return hψ.isTangleParam_arch (fun _ b => bif b then 1 else -1)
    (a := (0, true)) (b := (0, false)) (by simp) hχ₀ ?_ ?_ (hψ.isTransverseEnd_arch true)
    (hψ.isTransverseEnd_arch false) ?_ ?_ ?_
  · exact key.2.1 rfl rfl
  · show ψ (arch (fun t => 2 * t - 1) 1) = χ₀ (halfPlanePt 0 (-1))
    rw [arch_one_eq_halfPlanePt, h₀]
  · show ψ (arch (fun t => 2 * t - 1) 0) = χ₀ (halfPlanePt 0 1)
    rw [arch_zero_eq_halfPlanePt, h₀']
  · show (1 : ℝ) + (0 - 1) * 1 < 1 + (0 - 1) * 0
    norm_num
  · rintro ⟨c, e⟩ -
    show ¬((1 : ℝ) + (0 - 1) * 1 < 1 + (0 - 1) * endParam e ∧
      (1 : ℝ) + (0 - 1) * endParam e < 1 + (0 - 1) * 0)
    cases e <;> simp [endParam]
  · rintro ⟨c, e⟩ ⟨c', e'⟩ -
    have hc : c = 0 := Subsingleton.elim _ _
    have hc' : c' = 0 := Subsingleton.elim _ _
    subst hc hc'
    cases e <;> cases e' <;> simp [endParam]

/-- **The twisted corner arc with the states `-`, `+` on one boundary edge lies in the ideal of
bad arcs.**  Let `ψ` be an orientation-preserving chart of the oriented surface `S` at a
boundary puncture whose boundary points `ψ (0, 1)` and `ψ (0, -1)` are the boundary points
`(0, -1)` and `(0, 1)` of one orientation-preserving chart of `S` at the boundary.  The class of
the vertical ribbon over the standard curve around the puncture with heights going down from
`1` to `0`, with the state `-` on the ray which leaves the puncture and the state `+` on the
ray which arrives at it, lies in the two-sided ideal generated by the bad arcs. -/
theorem IsOrientedCorner.mk_arcTangle_arch_return_mem_badArcIdeal (hψ : IsOrientedCorner o ψ)
    (hχ₀ : IsOrientedHalfDisc o χ₀) (h₀ : ψ (halfPlanePt 0 1) = χ₀ (halfPlanePt 0 (-1)))
    (h₀' : ψ (halfPlanePt 0 (-1)) = χ₀ (halfPlanePt 0 1)) :
    StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return (-1) 1) ∈
      StatedSkein.badArcIdeal o R r := by
  rw [hψ.mk_arcTangle_arch_return_eq_smul R r hχ₀ h₀ h₀', Algebra.smul_def]
  exact TwoSidedIdeal.mul_mem_left _ _ _
    (TwoSidedIdeal.subset_span ⟨_, (isCornerArc_arcTangle_arch hψ hψ.isTangleParam_arch (-1) 1).isBadArc, rfl⟩)

/-- **The inverse of the twisted corner arc with the states `+`, `+` on one boundary edge.**
Let `ψ` be an orientation-preserving chart of the oriented surface `S` at a boundary puncture,
with the two charts at the boundary of
`Skein.IsOrientedCorner.exists_mk_arcTangle_arch_return_mul_sub_one_mem`.  Modulo the bad arcs
the twisted corner arc with the states `+`, `+` has as a right inverse `q` times the vertical
band with the states `-`, `-` over the image of the straight path of the bigon at the level
`-1`, a curve around the puncture, with heights going down from `-3` to `-4`. -/
theorem IsOrientedCorner.exists_mk_arcTangle_arch_return_mul_smul_sub_one_mem
    (hψ : IsOrientedCorner o ψ) (hχ₀ : IsOrientedHalfDisc o χ₀)
    (h₀ : ψ (halfPlanePt 0 1) = χ₀ (halfPlanePt 0 (-1)))
    (h₀' : ψ (halfPlanePt 0 (-1)) = χ₀ (halfPlanePt 0 1)) (hχ₁ : IsOrientedHalfDisc o χ₁)
    (h₁ : ψ (halfPlanePt 0 1) = χ₁ (halfPlanePt 0 (-1)))
    (h₁' : ψ (halfPlanePt 0 (-(2 * radius (-1)))) = χ₁ (halfPlanePt 0 1)) :
    ∃ hN : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => ψ (bigonCorner (Bigon.path (-1) t)))
        (fun t => -3 + (0 - 1) * t) (1 / 4)),
      StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return 1 1) *
          (((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (arcTangle hN (-1) (-1))) - 1 ∈
        StatedSkein.badArcIdeal o R r := by
  have hj := hψ.isMarkedEmbedding_comp_bigonCorner_empty
  obtain ⟨G, hG⟩ := Bigon.exists_linearMap_shear R r hj
  obtain ⟨φ, ha, hb, hc, hd⟩ := Bigon.exists_algHom_oqSL2_gen R r
  have hy : Function.Injective (![-1, 0] : Fin 2 → ℝ) := by
    intro i k h
    fin_cases i <;> fin_cases k <;> simp_all
  -- the upper arc is the twisted corner arc of `ψ`
  have hcongr : ∀ p ∈ bandRect,
      verticalBand (fun t => (ψ ∘ bigonCorner) (Bigon.path ((![-1, 0] : Fin 2 → ℝ) 1) t))
          (fun t => 1 + (0 - 1) * t) (1 / 4) p =
        verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => 1 + (0 - 1) * t)
          (1 / 4) p := fun p hp =>
    Prod.ext (congrArg ψ (bigonCorner_path hp.1)) rfl
  have hup : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand
        (fun t => (ψ ∘ bigonCorner) (Bigon.path ((![-1, 0] : Fin 2 → ℝ) 1) t))
        (fun t => 1 + (0 - 1) * t) (1 / 4)) :=
    hψ.isTangleParam_arch_return.congr_arcs fun _ p hp => hcongr p hp
  have hU : ∀ μ ν : ℤˣ, arcTangle hup μ ν = arcTangle hψ.isTangleParam_arch_return μ ν := by
    intro μ ν
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show bandSystemSet (fun i : Fin 0 => i.elim0) _ = bandSystemSet (fun i : Fin 0 => i.elim0) _
      rw [bandSystemSet_elim0, bandSystemSet_elim0]
      exact KRel.arcBandSet_congr fun _ p hp => hcongr p hp
    · show bandEnds (fun _ : Fin 1 => _) (fun _ b => bif b then ν else μ) =
        bandEnds (fun _ : Fin 1 => _) (fun _ b => bif b then ν else μ)
      exact KRel.bandEnds_congr (fun _ p hp => hcongr p hp) _
  obtain ⟨hN, hY⟩ := Bigon.exists_mk_shear_levelTangle_eq R r hj hy hχ₁
    (by
      show ψ (bigonCorner (Bigon.path 0 1)) = χ₁ (halfPlanePt 0 (-1))
      rw [bigonCorner_path (right_mem_Icc.2 zero_le_one), arch_one_eq_halfPlanePt, h₁])
    (by
      show ψ (bigonCorner (Bigon.path (-1) 0)) = χ₁ (halfPlanePt 0 1)
      rw [bigonCorner_path_zero, h₁']) hup
  -- the map of stated skein modules on the products of two arcs of the bigon and on the unit
  have hGmul : ∀ a₀ a₁ m₀ m₁ : ℤˣ,
      G (Bigon.arcs R r ![a₁] ![m₁] * Bigon.arcs R r ![a₀] ![m₀]) = StatedSkein.mk o R r
        ((Bigon.levelTangle ![-1, 0] ![0, 1] ![0, 1] hy Bigon.separated_flat₂
          Bigon.separated_flat₂ (Bigon.endLabels ![a₀, a₁] ![m₀, m₁])).shear hj
          (Bigon.isLeftGauge_linear 4).contMDiff
          ((Bigon.isLeftGauge_linear 4).isShearable _ (Bigon.isLeftAbove_levelBand_flat₂ _))) := by
    intro a₀ a₁ m₀ m₁
    rw [← Bigon.mk_levelTangle_flat_eq_mul,
      StatedSkein.mk_eq_of_isotopic (Bigon.isotopic_levelTangle Bigon.injective_levels₂
        Bigon.separated_flat₂ Bigon.separated_flat₂ hy Bigon.separated_flat₂
        Bigon.separated_flat₂ (fun i k => ?_) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _)]
    · exact hG _ _ 4 (Bigon.isLeftGauge_linear 4) (Bigon.isLeftAbove_levelBand_flat₂ _)
    · fin_cases i <;> fin_cases k <;> simp
  have hG1 : G 1 = 1 :=
    (hG (StatedTangle.empty _ _ ℤˣ) _ 4 (Bigon.isLeftGauge_linear 4) fun p hp => hp.elim).trans
      (congrArg (StatedSkein.mk o R r)
        (Subtype.ext (Prod.ext (image_empty _) (funext fun l => image_empty _))))
  -- the relation `a d = 1 + q⁻² c b` of the bigon, in the surface
  have e1 := congrArg (fun x => G (φ x)) (QuantumGroup.OqSL2.a_mul_d (R := R) (q := r ^ 4))
  simp only [Units.smul_def, map_add, map_mul, map_smul, map_one, ha, hb, hc, hd] at e1
  rw [hGmul, hGmul, hG1, (hY (-1) 1 (-1) 1).2 rfl rfl, (hY 1 (-1) (-1) 1).1 rfl, hU, hU] at e1
  refine ⟨hN, ?_⟩
  have e : StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return 1 1) *
      (((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (arcTangle hN (-1) (-1))) - 1 =
        algebraMap R _ (((r ^ 4)⁻¹ : Rˣ) : R) *
        (algebraMap R _ (((r ^ 2)⁻¹ : Rˣ) : R) *
          (StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return (-1) 1) *
            StatedSkein.mk o R r (arcTangle hN 1 (-1)))) := by
    rw [mul_smul_comm, e1, ← Algebra.smul_def, ← Algebra.smul_def]
    abel
  refine Eq.subst (motive := fun x => x ∈ StatedSkein.badArcIdeal o R r) e.symm ?_
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
    (TwoSidedIdeal.mul_mem_right _ _ _
      (hψ.mk_arcTangle_arch_return_mem_badArcIdeal R r hχ₀ h₀ h₀')))

/-- **The twisted corner arc with the states `+`, `+` on one boundary edge has a right inverse
modulo the bad arcs.**  Let `ψ` be an orientation-preserving chart of the oriented surface `S`
at a boundary puncture.  Let the arriving end `ψ (0, 1)` be the boundary point `(0, -1)` of two
orientation-preserving charts of `S` at the boundary whose boundary points `(0, 1)` are the
points `ψ (0, -1)` and `ψ (0, -2 ρ)` of the ray which leaves the puncture, where
`ρ = Skein.CornerStrip.radius (-1)`: the two boundary rays at the puncture lie on one boundary
edge, on which the arriving end comes after these two points.  Then the class of the vertical
ribbon over the standard curve around the puncture with heights going down from `1` to `0` and
the states `+`, `+` has a right inverse modulo the two-sided ideal generated by the bad arcs.
Indeed the relation `a d = 1 + q⁻² c b` among the arcs of the bigon goes, under the shear of
the bigon around the puncture into `S`, to a relation in which `a` and `c` go to multiples of
products whose first factors are the twisted corner arcs with the states `+`, `+` and `-`,
`+`. -/
theorem IsOrientedCorner.exists_mk_arcTangle_arch_return_mul_sub_one_mem
    (hψ : IsOrientedCorner o ψ) (hχ₀ : IsOrientedHalfDisc o χ₀)
    (h₀ : ψ (halfPlanePt 0 1) = χ₀ (halfPlanePt 0 (-1)))
    (h₀' : ψ (halfPlanePt 0 (-1)) = χ₀ (halfPlanePt 0 1)) (hχ₁ : IsOrientedHalfDisc o χ₁)
    (h₁ : ψ (halfPlanePt 0 1) = χ₁ (halfPlanePt 0 (-1)))
    (h₁' : ψ (halfPlanePt 0 (-(2 * radius (-1)))) = χ₁ (halfPlanePt 0 1)) :
    ∃ N : StatedSkein o R r,
      StatedSkein.mk o R r (arcTangle hψ.isTangleParam_arch_return 1 1) * N - 1 ∈
        StatedSkein.badArcIdeal o R r := by
  obtain ⟨hN, h⟩ :=
    hψ.exists_mk_arcTangle_arch_return_mul_smul_sub_one_mem R r hχ₀ h₀ h₀' hχ₁ h₁ h₁'
  exact ⟨_, h⟩

end Skein
