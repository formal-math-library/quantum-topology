/-
Stretching the thickened bigon along its first coordinate, and the two squeezing functions.
-/
import Canon.Lemmas.Skein.BigonCollar
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Manifold.IccCurve

/-!
# Stretching the thickened bigon

The thickened bigon is `([0, 1] × ℝ) × ℝ`.  For an increasing smooth function `φ` of the line
that fixes `0` and `1`, the stretching `((x, y), h) ↦ ((φ x, y), h)` is the end of an interior
diffeotopy: the functions `x ↦ (1 - χ u) x + χ u φ x`, for a smooth step `χ`, are increasing and
fix `0` and `1`, and they run from the identity to `φ`.  So a stated tangle of the bigon and its
image under the stretching are isotopic.  The two squeezing functions of a collared tangle are
functions of this kind.

## Main results

* `Skein.Bigon.exists_isInteriorDiffeotopy_stretch`: the stretching by `φ` is the end of an
  interior diffeotopy of the thickened bigon.
* `Skein.Bigon.squeezeRight_spec`, `Skein.Bigon.squeezeLeft_spec`: the squeezing functions are
  smooth and increasing, fix `0` and `1`, and are affine away from one collar.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-! ### The squeezing functions -/

/-- The squeezing function to the right: smooth, fixes `0` and `1`, with positive derivative,
and equal to `x ↦ (x + 1) / 2` from `δ` on. -/
theorem squeezeRight_spec {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ContDiff ℝ ∞ (squeezeRight δ) ∧ squeezeRight δ 0 = 0 ∧ squeezeRight δ 1 = 1 ∧
      (∀ x, 0 < deriv (squeezeRight δ) x) ∧ StrictMono (squeezeRight δ) ∧
      ∀ x, δ ≤ x → squeezeRight δ x = (x + 1) / 2 := by
  have hg : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x / δ) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hmono : Monotone fun x : ℝ => Real.smoothTransition (x / δ) := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hxy hδ.le)
  have hder : ∀ x, 0 < deriv (squeezeRight δ) x := fun x => by
    have h1 : HasDerivAt (squeezeRight δ)
        ((1 + deriv (fun x : ℝ => Real.smoothTransition (x / δ)) x) / 2) x :=
      ((hasDerivAt_id x).add ((hg.differentiable (by simp)) x).hasDerivAt).div_const 2
    rw [h1.deriv]
    have h2 := hmono.deriv_nonneg (x := x)
    linarith
  refine ⟨(contDiff_id.add hg).div_const 2, ?_, ?_, hder, strictMono_of_deriv_pos hder,
    fun x hx => ?_⟩
  · simp [squeezeRight]
  · have h1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [squeezeRight, Real.smoothTransition.one_of_one_le h1]
    norm_num
  · have h1 : (1 : ℝ) ≤ x / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [squeezeRight, Real.smoothTransition.one_of_one_le h1]

/-- The squeezing function to the left: smooth, fixes `0` and `1`, with positive derivative,
and equal to `x ↦ x / 2` up to `1 - δ`. -/
theorem squeezeLeft_spec {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ContDiff ℝ ∞ (squeezeLeft δ) ∧ squeezeLeft δ 0 = 0 ∧ squeezeLeft δ 1 = 1 ∧
      (∀ x, 0 < deriv (squeezeLeft δ) x) ∧ StrictMono (squeezeLeft δ) ∧
      ∀ x, x ≤ 1 - δ → squeezeLeft δ x = x / 2 := by
  have hg : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((1 - x) / δ) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
  have hanti : Antitone fun x : ℝ => Real.smoothTransition ((1 - x) / δ) := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hder : ∀ x, 0 < deriv (squeezeLeft δ) x := fun x => by
    have h1 : HasDerivAt (squeezeLeft δ)
        ((1 - deriv (fun x : ℝ => Real.smoothTransition ((1 - x) / δ)) x) / 2) x :=
      (((hasDerivAt_id x).add_const 1).sub
        ((hg.differentiable (by simp)) x).hasDerivAt).div_const 2
    rw [h1.deriv]
    have h2 := hanti.deriv_nonpos (x := x)
    linarith
  refine ⟨((contDiff_id.add contDiff_const).sub hg).div_const 2, ?_, ?_, hder,
    strictMono_of_deriv_pos hder, fun x hx => ?_⟩
  · have h1 : (1 : ℝ) ≤ (1 - 0) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [squeezeLeft, Real.smoothTransition.one_of_one_le h1]
    norm_num
  · simp [squeezeLeft]
  · have h1 : (1 : ℝ) ≤ (1 - x) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [squeezeLeft, Real.smoothTransition.one_of_one_le h1]
    ring

/-! ### Stretching by an increasing function -/

section Stretch

variable {ψ : ℝ → ℝ}

/-- An increasing function of the line that fixes `0` and `1` maps the segment `[0, 1]` into
itself. -/
theorem mem_Icc_of_strictMono (hm : StrictMono ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ψ x ∈ Icc (0 : ℝ) 1 :=
  ⟨h0 ▸ hm.monotone hx.1, h1 ▸ hm.monotone hx.2⟩

/-- The first coordinate of the stretching by an increasing function that fixes `0` and `1` is
the value of the function: it is not cut off. -/
theorem coe_projIcc_of_strictMono (hm : StrictMono ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (z : Icc (0 : ℝ) 1) : ((projIcc 0 1 zero_le_one (ψ z) : Icc (0 : ℝ) 1) : ℝ) = ψ z := by
  rw [projIcc_of_mem zero_le_one (mem_Icc_of_strictMono hm h0 h1 z.2)]

/-- The stretching of the thickened strip is the product of a map of the segment and of two
identities. -/
theorem stretch_eq_prodMap (ψ : ℝ → ℝ) :
    stretch ψ = Prod.map (Prod.map (fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z)) id)
      id :=
  rfl

/-- The stretching by an increasing function that fixes `0` and `1` is injective. -/
theorem injective_stretch (hm : StrictMono ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) :
    Function.Injective (stretch ψ) := by
  intro p q hpq
  have hx : (p.1.1 : ℝ) = q.1.1 := by
    have h := congrArg (fun r : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (r.1.1 : ℝ)) hpq
    simp only [stretch] at h
    rw [coe_projIcc_of_strictMono hm h0 h1, coe_projIcc_of_strictMono hm h0 h1] at h
    exact hm.injective h
  have hy : (stretch ψ p).1.2 = (stretch ψ q).1.2 := by rw [hpq]
  have hh : (stretch ψ p).2 = (stretch ψ q).2 := by rw [hpq]
  exact Prod.ext (Prod.ext (Subtype.ext hx) hy) hh

/-- The map of the segment induced by a smooth increasing function that fixes `0` and `1` is
smooth. -/
theorem contMDiff_projIcc_comp (hψ : ContDiff ℝ ∞ ψ) (hm : StrictMono ψ) (h0 : ψ 0 = 0)
    (h1 : ψ 1 = 1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨continuous_projIcc.comp (hψ.continuous.comp continuous_subtype_val), ?_⟩
  have h : ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ fun z : Icc (0 : ℝ) 1 =>
      projIcc 0 1 zero_le_one (ψ z)) = fun z : Icc (0 : ℝ) 1 => ψ z :=
    funext fun z => coe_projIcc_of_strictMono hm h0 h1 z
  rw [h]
  exact Manifold.contMDiff_comp_subtypeVal_Icc hψ

/-- The map of the segment induced by a smooth function with positive derivative that fixes `0`
and `1` is an immersion, end points included. -/
theorem injective_mfderiv_projIcc_comp (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ x, 0 < deriv ψ x)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (z : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z)) z) := by
  have hm : StrictMono ψ := strictMono_of_deriv_pos hd
  have hseg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z)) z :=
    (contMDiff_projIcc_comp hψ hm h0 h1 z).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (projIcc 0 1 zero_le_one (ψ z)) :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp z hval hseg
  have h : ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ fun z : Icc (0 : ℝ) 1 =>
      projIcc 0 1 zero_le_one (ψ z)) = fun z : Icc (0 : ℝ) 1 => ψ z :=
    funext fun z => coe_projIcc_of_strictMono hm h0 h1 z
  have hinj := Manifold.injective_mfderiv_comp_subtypeVal_Icc z
    ((hψ.differentiable (by simp)) (z : ℝ)) (hd z).ne'
  rw [← h, hcomp] at hinj
  exact Function.Injective.of_comp hinj

/-- The stretching by a smooth function with positive derivative that fixes `0` and `1` is an
immersion of the thickened strip, boundary points included. -/
theorem injective_mfderiv_stretch (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ x, 0 < deriv ψ x)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Function.Injective (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (stretch ψ) p) := by
  have hm : StrictMono ψ := strictMono_of_deriv_pos hd
  have hseg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1)
      (fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z)) p.1.1 :=
    (contMDiff_projIcc_comp hψ hm h0 h1 p.1.1).mdifferentiableAt (by simp)
  have hid1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p.1.2 := mdifferentiableAt_id
  have hid2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p.2 := mdifferentiableAt_id
  have hmap : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (Prod.map (fun z : Icc (0 : ℝ) 1 => projIcc 0 1 zero_le_one (ψ z)) (id : ℝ → ℝ)) p.1 :=
    hseg.prodMap hid1
  rw [stretch_eq_prodMap, mfderiv_prodMap hmap hid2, mfderiv_prodMap hseg hid1, mfderiv_id,
    mfderiv_id]
  exact ((injective_mfderiv_projIcc_comp hψ hd h0 h1 p.1.1).prodMap
    Function.injective_id).prodMap Function.injective_id

/-- A point of the thickened strip is an interior point exactly when its first coordinate lies
strictly between `0` and `1`. -/
theorem isInteriorPoint_thickStrip_iff (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).IsInteriorPoint p ↔
      0 < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < 1 := by
  rw [isInteriorPoint_prod_real_iff, isInteriorPoint_prod_real_iff]
  exact Manifold.mem_interior_Icc_iff p.1.1

/-- The stretching by an increasing function that fixes `0` and `1` moves interior points only,
to interior points. -/
theorem isInteriorPoint_of_stretch_ne (hm : StrictMono ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : stretch ψ p ≠ p) :
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).IsInteriorPoint p ∧
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (stretch ψ p) := by
  have hne0 : (p.1.1 : ℝ) ≠ 0 := fun h => hp <| by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    show ((projIcc 0 1 zero_le_one (ψ p.1.1) : Icc (0 : ℝ) 1) : ℝ) = p.1.1
    rw [coe_projIcc_of_strictMono hm h0 h1, h, h0]
  have hne1 : (p.1.1 : ℝ) ≠ 1 := fun h => hp <| by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    show ((projIcc 0 1 zero_le_one (ψ p.1.1) : Icc (0 : ℝ) 1) : ℝ) = p.1.1
    rw [coe_projIcc_of_strictMono hm h0 h1, h, h1]
  have hpos : 0 < (p.1.1 : ℝ) := lt_of_le_of_ne p.1.1.2.1 (Ne.symm hne0)
  have hlt : (p.1.1 : ℝ) < 1 := lt_of_le_of_ne p.1.1.2.2 hne1
  rw [isInteriorPoint_thickStrip_iff, isInteriorPoint_thickStrip_iff]
  refine ⟨⟨hpos, hlt⟩, ?_⟩
  show 0 < ((projIcc 0 1 zero_le_one (ψ p.1.1) : Icc (0 : ℝ) 1) : ℝ) ∧
    ((projIcc 0 1 zero_le_one (ψ p.1.1) : Icc (0 : ℝ) 1) : ℝ) < 1
  rw [coe_projIcc_of_strictMono hm h0 h1]
  exact ⟨lt_of_eq_of_lt h0.symm (hm hpos), lt_of_lt_of_eq (hm hlt) h1⟩

end Stretch

/-! ### From the identity to the stretching -/

/-- The function `x ↦ (1 - χ u) x + χ u φ x`, where `χ` is the smooth step from `0` to `1`: the
identity for `u ≤ 0`, the function `φ` for `u ≥ 1`, and a convex combination of the two in
between. -/
def stretchFamily (φ : ℝ → ℝ) (u x : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * x + Real.smoothTransition u * φ x

variable {φ : ℝ → ℝ}

/-- The family starts at the identity. -/
theorem stretchFamily_zero (φ : ℝ → ℝ) : stretchFamily φ 0 = id := by
  funext x
  simp [stretchFamily]

/-- The family ends at the function `φ`. -/
theorem stretchFamily_one (φ : ℝ → ℝ) : stretchFamily φ 1 = φ := by
  funext x
  simp [stretchFamily]

/-- The family is jointly smooth. -/
theorem contDiff_stretchFamily (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => stretchFamily φ q.1 q.2 := by
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hχ).mul contDiff_snd).add (hχ.mul (hφ.comp contDiff_snd))

/-- Each function of the family has positive derivative, if `φ` has. -/
theorem deriv_stretchFamily_pos (hφ : ContDiff ℝ ∞ φ) (hd : ∀ x, 0 < deriv φ x) (u x : ℝ) :
    0 < deriv (stretchFamily φ u) x := by
  have h1 : HasDerivAt φ (deriv φ x) x := ((hφ.differentiable (by simp)) x).hasDerivAt
  have h2 : HasDerivAt (stretchFamily φ u)
      ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv φ x) x :=
    ((hasDerivAt_id x).const_mul (1 - Real.smoothTransition u)).add
      (h1.const_mul (Real.smoothTransition u))
  rw [h2.deriv]
  have h3 := Real.smoothTransition.nonneg u
  have h4 := Real.smoothTransition.le_one u
  rcases h3.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have h5 := mul_pos h (hd x)
    linarith

/-- **The stretching is the end of an interior diffeotopy.**  For a smooth function `φ` with
`φ 0 = 0`, `φ 1 = 1` and positive derivative, the stretching `((x, y), h) ↦ ((φ x, y), h)` of the
thickened strip is the end of an interior diffeotopy: the stretchings by the functions
`x ↦ (1 - χ u) x + χ u φ x`, with `χ` the smooth step. -/
theorem exists_isInteriorDiffeotopy_stretch (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (hd : ∀ x, 0 < deriv φ x) :
    ∃ Φ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ ∧ Φ 1 = stretch φ := by
  have hm : ∀ u, StrictMono (stretchFamily φ u) := fun u =>
    strictMono_of_deriv_pos (deriv_stretchFamily_pos hφ hd u)
  have hz : ∀ u, stretchFamily φ u 0 = 0 := fun u => by simp [stretchFamily, h0]
  have ho : ∀ u, stretchFamily φ u 1 = 1 := fun u => by simp [stretchFamily, h1]
  have hsm : ∀ u, ContDiff ℝ ∞ (stretchFamily φ u) := fun u =>
    (contDiff_stretchFamily hφ).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u => stretch (stretchFamily φ u), ⟨?_, ?_, fun u _ => injective_stretch (hm u)
    (hz u) (ho u), fun u _ p => injective_mfderiv_stretch (hsm u)
    (deriv_stretchFamily_pos hφ hd u) (hz u) (ho u) p, fun u _ p hp =>
    isInteriorPoint_of_stretch_ne (hm u) (hz u) (ho u) hp⟩, by simp only [stretchFamily_one]⟩
  · have hx : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => (q.2.1.1 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd))
    have hval : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => stretchFamily φ q.1 q.2.1.1 :=
      (contDiff_stretchFamily hφ).contMDiff.comp (contMDiff_fst.prodMk_space hx)
    refine (ContMDiff.prodMk ?_ (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨continuous_projIcc.comp hval.continuous, ?_⟩
    have h : ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ =>
        projIcc 0 1 zero_le_one (stretchFamily φ q.1 q.2.1.1)) =
        fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => stretchFamily φ q.1 q.2.1.1 :=
      funext fun q => coe_projIcc_of_strictMono (hm q.1) (hz q.1) (ho q.1) q.2.1.1
    rw [h]
    exact hval
  · funext p
    simp only [stretchFamily_zero, stretch, id_eq, projIcc_val]

end Skein.Bigon
