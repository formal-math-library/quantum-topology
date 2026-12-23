/-
Sets swept out by round cylinders, their connected components, and curves on the unit circle.
-/
import Canon.Lemmas.Skein.CylinderBands
import Canon.Lemmas.Topology.FinitePieces

/-!
# Sets swept out by round cylinders

The round cylinders over the unit circle of the plane sweep out explicit subsets of the thickened
plane `(ℝ × ℝ) × ℝ`.  This file identifies these subsets, counts their connected components, and
shows that no immersed surface lies on the unit circle.

## Main results

* `Skein.setOf_cylinderBands`: the set swept out by the cylinders at the heights `m i`.
* `Skein.card_connectedComponents_cylinders`: cylinders at separated heights sweep out a set with
  one connected component for each cylinder.
* `Skein.not_injective_mfderiv_of_eventually_mem_unitCircle`: a map of the plane that sends a
  neighbourhood of a point into the unit circle is not an immersion at that point.
* `Skein.not_injective_mfderiv_cubicCylinder`, `Skein.injective_mfderiv_cubicCylinder`: the
  cylinder with its width coordinate cubed is an immersion exactly off its core.
* `Skein.setOf_cubicCylinder`: it sweeps out the round cylinder all the same.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

/-- The strips `ℝ × [-1, 1]` of the round cylinders of half-height `r > 0` at the heights `m i`
sweep out the points over the unit circle whose height is within `r` of one of the `m i`. -/
theorem setOf_cylinderBands {κ : Type*} (m : κ → ℝ) {r : ℝ} (hr : 0 < r) :
    {x : (ℝ × ℝ) × ℝ | ∃ i s t, |t| ≤ 1 ∧
        verticalBand unitCircleCurve (fun _ => m i) r (s, t) = x} =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i, |x.2 - m i| ≤ r} := by
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    have h1 : unitCircleCurve s ∈ range unitCircleCurve := mem_range_self s
    rw [range_unitCircleCurve] at h1
    refine ⟨h1, i, ?_⟩
    simp only [verticalBand, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    calc r * |t| ≤ r * 1 := mul_le_mul_of_nonneg_left ht hr.le
      _ = r := mul_one r
  · rintro ⟨h1, i, h2⟩
    have h3 : x.1 ∈ range unitCircleCurve := by
      rw [range_unitCircleCurve]
      exact h1
    obtain ⟨s, hs⟩ := h3
    refine ⟨i, s, (x.2 - m i) / r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact h2
    · simp only [verticalBand]
      rw [hs, mul_div_cancel₀ _ hr.ne']
      exact Prod.ext rfl (by simp)

/-- Round cylinders of half-height `r` over the unit circle at heights `m i` which are pairwise
more than `2 r` apart sweep out a set with exactly one connected component for each cylinder. -/
theorem card_connectedComponents_cylinders {n : ℕ} (m : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hsep : ∀ i j, i ≠ j → 2 * r < |m i - m j|) :
    Nat.card (ConnectedComponents
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i, |x.2 - m i| ≤ r}) = n := by
  have hset : {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i, |x.2 - m i| ≤ r} =
      ⋃ i, range unitCircleCurve ×ˢ Icc (m i - r) (m i + r) := by
    rw [range_unitCircleCurve]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, i, h2, h3⟩
      exact ⟨i, h1, by linarith, by linarith⟩
    · rintro ⟨i, h1, h2, h3⟩
      exact ⟨h1, i, by linarith, by linarith⟩
  have hconn : ∀ i, IsConnected (range unitCircleCurve ×ˢ Icc (m i - r) (m i + r)) := fun i =>
    (isConnected_range contDiff_unitCircleCurve.continuous).prod (isConnected_Icc (by linarith))
  have hclosed : ∀ i, IsClosed (range unitCircleCurve ×ˢ Icc (m i - r) (m i + r)) := by
    intro i
    refine IsClosed.prod ?_ isClosed_Icc
    rw [range_unitCircleCurve]
    exact isClosed_eq (by fun_prop) continuous_const
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i => range unitCircleCurve ×ˢ Icc (m i - r) (m i + r)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    have h1 := hsep i j hij
    rw [lt_abs] at h1
    rcases h1 with h1 | h1 <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  rw [hset, FinitePieces.card_connectedComponents hconn hclosed hdisj, Nat.card_fin]

/-- A map of the plane into the thickened plane which is differentiable at a point and sends a
neighbourhood of that point into the unit circle at height `0` does not have an injective
differential there: the circle is a curve, and contains no immersed piece of surface. -/
theorem not_injective_mfderiv_of_eventually_mem_unitCircle {β : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {p : ℝ × ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) β p)
    (h : ∀ᶠ q in 𝓝 p, (β q).1.1 ^ 2 + (β q).1.2 ^ 2 = 1 ∧ (β q).2 = 0) :
    ¬Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) β p) := by
  intro hinj
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => (β q).1) p := hβ.fst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (β q).2) p := hβ.snd
  have hD : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) β p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => (β q).1) p).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => (β q).2) p) := mfderiv_prodMk h1 h2
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hD
  have d1 : DifferentiableAt ℝ (fun q => (β q).1) p := mdifferentiableAt_iff_differentiableAt.1 h1
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ (fun q => (β q).1) p with hA
  set a : ℝ × ℝ := (β p).1 with ha
  -- the second component is locally constant
  have e2 : fderiv ℝ (fun q => (β q).2) p = 0 := by
    have hev : (fun q => (β q).2) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := h.mono fun q hq => hq.2
    rw [hev.fderiv_eq]
    simp
  -- the first component stays on the unit circle
  have e1 : ∀ v : ℝ × ℝ, a.1 * (A v).1 + a.2 * (A v).2 = 0 := by
    intro v
    have hN : HasFDerivAt (fun q => (β q).1.1 ^ 2 + (β q).1.2 ^ 2)
        ((2 • a.1 ^ (2 - 1)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A +
          (2 • a.2 ^ (2 - 1)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp A) p :=
      (d1.hasFDerivAt.fst.pow 2).add (d1.hasFDerivAt.snd.pow 2)
    have hev : (fun q => (β q).1.1 ^ 2 + (β q).1.2 ^ 2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
      h.mono fun q hq => hq.1
    have h0 : fderiv ℝ (fun q => (β q).1.1 ^ 2 + (β q).1.2 ^ 2) p = 0 := by
      rw [hev.fderiv_eq]
      simp
    rw [hN.fderiv] at h0
    have h3 := DFunLike.congr_fun h0 v
    simp at h3
    linarith
  have hcirc : a.1 ^ 2 + a.2 ^ 2 = 1 := h.self_of_nhds.1
  -- so the differential takes its values on the tangent line of the circle
  have key : ∀ v : ℝ × ℝ, A v = (a.1 * (A v).2 - a.2 * (A v).1) • ((-a.2, a.1) : ℝ × ℝ) := by
    intro v
    have := e1 v
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-(A v).1) * hcirc + a.1 * this
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-(A v).2) * hcirc + a.2 * this
  have hDv : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) β p v =
      ((A v, (0 : ℝ)) : (ℝ × ℝ) × ℝ) := by
    intro v
    rw [hD, e2]
    rfl
  set c₁ : ℝ := a.1 * (A (1, 0)).2 - a.2 * (A (1, 0)).1 with hc₁
  set c₂ : ℝ := a.1 * (A (0, 1)).2 - a.2 * (A (0, 1)).1 with hc₂
  have hzero : A ((c₂, -c₁) : ℝ × ℝ) = 0 := by
    have hv : ((c₂, -c₁) : ℝ × ℝ) = c₂ • ((1, 0) : ℝ × ℝ) - c₁ • ((0, 1) : ℝ × ℝ) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [hv, map_sub, map_smul, map_smul, key (1, 0), key (0, 1), ← hc₁, ← hc₂, smul_smul,
      smul_smul, mul_comm, sub_self]
  have h4 : ((c₂, -c₁) : ℝ × ℝ) = 0 :=
    hinj ((hDv _).trans ((congrArg (fun w => ((w, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) hzero).trans
      (((hDv 0).trans (by rw [map_zero])).symm)))
  have hc₁0 : c₁ = 0 := by
    have := congrArg Prod.snd h4
    simpa using this
  have h5 : A ((1, 0) : ℝ × ℝ) = 0 := by
    rw [key (1, 0), ← hc₁, hc₁0, zero_smul]
  have h6 : ((1, 0) : ℝ × ℝ) = 0 :=
    hinj ((hDv _).trans ((congrArg (fun w => ((w, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) h5).trans
      (((hDv 0).trans (by rw [map_zero])).symm)))
  have := congrArg Prod.fst h6
  simp at this

/-! ### The cylinder with its width coordinate cubed

The map `(s, t) ↦ (unitCircleCurve s, t ^ 3)` of the plane into the thickened plane is smooth, has
period `1` in `s`, is injective up to that period and maps the strip `ℝ × [-1, 1]` onto the round
cylinder between the heights `-1` and `1`.  Its differential is injective exactly off the line
`t = 0`: it satisfies every condition on a band but the injectivity of the differential. -/

/-- The map `(s, t) ↦ (s, t ^ 3)` of the plane has the differential `(v, w) ↦ (v, 3 t ^ 2 w)`. -/
theorem hasFDerivAt_cubeSnd (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 ^ 3))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  refine HasFDerivAt.prodMk hasFDerivAt_fst ?_
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 3
  have e : (3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      (3 • p.2 ^ (3 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    congr 1
    simp
  rw [e]
  exact h

/-- The cylinder with its width coordinate cubed is a smooth map. -/
theorem contMDiff_cubicCylinder :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (unitCircleCurve p.1, p.2 ^ 3)) := by
  refine ContMDiff.prodMk ?_ ?_
  · exact (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve).comp
      (contMDiff_iff_contDiff.2 contDiff_fst)
  · exact contMDiff_iff_contDiff.2 (by fun_prop)

/-- The differential of the cylinder with its width coordinate cubed is the differential of the
round cylinder applied to `(v, 3 t ^ 2 w)`. -/
theorem mfderiv_cubicCylinder (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (fun q : ℝ × ℝ => (unitCircleCurve q.1, q.2 ^ 3)) p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (verticalBand unitCircleCurve (fun _ => 0) 1) (p.1, p.2 ^ 3)
        ((v.1, 3 * p.2 ^ 2 * v.2) : ℝ × ℝ) := by
  have hfun : (fun q : ℝ × ℝ => (unitCircleCurve q.1, q.2 ^ 3)) =
      verticalBand unitCircleCurve (fun _ => 0) 1 ∘ fun q : ℝ × ℝ => (q.1, q.2 ^ 3) := by
    funext q
    simp [verticalBand]
  have hκ := hasFDerivAt_cubeSnd p
  have hvB : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (verticalBand unitCircleCurve (fun _ => 0) 1) (p.1, p.2 ^ 3) :=
    (contMDiff_verticalBand (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve)
      contDiff_const 1).mdifferentiableAt (by simp)
  rw [hfun, mfderiv_comp p hvB hκ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hκ.fderiv]
  rfl

/-- Along the core `t = 0` the differential of the cylinder with its width coordinate cubed is
not injective. -/
theorem not_injective_mfderiv_cubicCylinder (s : ℝ) :
    ¬Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (unitCircleCurve q.1, q.2 ^ 3)) (s, 0)) := by
  intro h
  have h1 := mfderiv_cubicCylinder (s, 0) (0, 1)
  have h2 : ((((0 : ℝ), (1 : ℝ)) : ℝ × ℝ).1, 3 * ((s, (0 : ℝ)) : ℝ × ℝ).2 ^ 2 *
      (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ).2) = (0 : ℝ × ℝ) := by
    simp
  have h3 := h ((h1.trans ((congrArg _ h2).trans (map_zero _))).trans (map_zero _).symm)
  have h4 := congrArg Prod.snd h3
  exact one_ne_zero h4

/-- Off the core `t = 0` the differential of the cylinder with its width coordinate cubed is
injective. -/
theorem injective_mfderiv_cubicCylinder {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (unitCircleCurve q.1, q.2 ^ 3)) p) := by
  intro v w hvw
  have e1 := mfderiv_cubicCylinder p v
  have e2 := mfderiv_cubicCylinder p w
  have hinj := mfderiv_verticalBand_injective (I := 𝓘(ℝ, ℝ × ℝ)) (γ := unitCircleCurve)
    (h := fun _ => 0) (r := 1) one_ne_zero (p := (p.1, p.2 ^ 3))
    ((contMDiff_iff_contDiff.2 contDiff_unitCircleCurve).mdifferentiableAt (by simp))
    (differentiableAt_const _) (mfderiv_unitCircleCurve_ne_zero _)
  have h1 := hinj (e1.symm.trans (hvw.trans e2))
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only at h2 h3
  have h4 : (3 * p.2 ^ 2) ≠ 0 := by positivity
  exact Prod.ext h2 (mul_left_cancel₀ h4 h3)

/-- Two points have the same image under the cylinder with its width coordinate cubed exactly
when their second coordinates agree and their first coordinates differ by an integer. -/
theorem cubicCylinder_eq_iff {s t s' t' : ℝ} :
    ((unitCircleCurve s, t ^ 3) : (ℝ × ℝ) × ℝ) = (unitCircleCurve s', t' ^ 3) ↔
      t = t' ∧ ∃ k : ℤ, s' = s + k := by
  rw [Prod.mk.injEq, unitCircleCurve_eq_iff, and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    have := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective
    exact this h
  · rintro rfl
    rfl

/-- The closed strip `ℝ × [-1, 1]` of the cylinder with its width coordinate cubed sweeps out the
round cylinder of radius `1` between the heights `-1` and `1`. -/
theorem setOf_cubicCylinder :
    {x : (ℝ × ℝ) × ℝ | ∃ (_ : Fin 1) (s t : ℝ), |t| ≤ 1 ∧ (unitCircleCurve s, t ^ 3) = x} =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ |x.2| ≤ 1} := by
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have h1 : unitCircleCurve s ∈ range unitCircleCurve := mem_range_self s
    rw [range_unitCircleCurve] at h1
    refine ⟨h1, ?_⟩
    show |t ^ 3| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg t) ht
  · rintro ⟨h1, h2⟩
    have h3 : x.1 ∈ range unitCircleCurve := by
      rw [range_unitCircleCurve]
      exact h1
    obtain ⟨s, hs⟩ := h3
    have h4 : x.2 ∈ (fun t : ℝ => t ^ 3) '' Icc (-1 : ℝ) 1 := by
      refine intermediate_value_Icc (by norm_num) (continuous_pow 3).continuousOn ?_
      rw [abs_le] at h2
      exact ⟨by norm_num; exact h2.1, by norm_num; exact h2.2⟩
    obtain ⟨t, ht, ht3⟩ := h4
    exact ⟨0, s, t, abs_le.2 ht, Prod.ext hs ht3⟩

end Skein
