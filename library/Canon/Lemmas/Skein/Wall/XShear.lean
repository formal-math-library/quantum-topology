/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Shears across the wall as diffeomorphisms of the thickened surface

A smooth family of shears of `ℝ³` along the first coordinate, with compact support
(`Skein.KRel.IsXShearFamily`), consists of diffeomorphisms of `ℝ³` whose inverses depend smoothly
on the parameter.  Implanted through a wall chart, it is a smooth family of diffeomorphisms of
the thickened surface `S × ℝ` which fix the points over the boundary.  The families of shears are
closed under convex combinations, compositions and blends with a diffeomorphism of the line.

## Main results

* `Skein.KRel.IsXShearFamily.exists_contDiff_inverse`: the inverses of the shears of a family
  depend smoothly on the parameter and the point.
* `Skein.KRel.isXShearFamily_id`, `Skein.KRel.IsXShearFamily.convex`,
  `Skein.KRel.IsXShearFamily.comp`, `Skein.KRel.isXShearFamily_blend`: constructions of families
  of shears.
* `Skein.KRel.IsWallChart.exists_diffeomorph_family_xShear`: a family of shears implanted through
  a wall chart is a smooth family of diffeomorphisms of the thickened surface.

The image of a family of germs of tangles under such a diffeomorphism is a family of germs of
tangles by `Skein.KRel.IsTangleGermFamily.comp_diffeomorph` of `Wall/JunctionChain.lean`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Families of shears -/

namespace IsXShearFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : P × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}

/-- Along a line parallel to the first axis the profile of a shear takes every value. -/
theorem exists_line_eq (h : IsXShearFamily g K) (a : P) (y z c : ℝ) :
    ∃ x : ℝ, g (a, !₂[x, y, z]) = c := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  have hout : ∀ x : ℝ, R < |x| → g (a, !₂[x, y, z]) = x := by
    intro x hx
    have hn : (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∉ K := by
      intro hk
      have h1 := hR hk
      rw [mem_closedBall_zero_iff] at h1
      have h2 : ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 0‖ ≤
          ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ := PiLp.norm_apply_le _ 0
      have h3 : ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 0‖ = |x| := by simp
      rw [h3] at h2
      linarith
    simpa using h.eq_of_notMem a _ hn
  have hb0 : 0 ≤ |R| + |c| := by positivity
  have hb : R < |(|R| + |c| + 1)| := by
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self R, abs_nonneg c]
  have h1 : g (a, !₂[-(|R| + |c| + 1), y, z]) = -(|R| + |c| + 1) :=
    hout _ (by rwa [abs_neg])
  have h2 : g (a, !₂[|R| + |c| + 1, y, z]) = |R| + |c| + 1 := hout _ hb
  have hc : c ∈ Icc (g (a, !₂[-(|R| + |c| + 1), y, z])) (g (a, !₂[|R| + |c| + 1, y, z])) := by
    rw [h1, h2]
    constructor <;> linarith [neg_abs_le c, le_abs_self c, abs_nonneg R]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -(|R| + |c| + 1) ≤ |R| + |c| + 1)
    (h.contDiff_line a y z).continuous.continuousOn hc
  exact ⟨x, hx⟩

/-- The shears of a family are surjective. -/
theorem surjective_xShear (h : IsXShearFamily g K) (a : P) :
    Surjective (xShear fun q => g (a, q)) := by
  intro y
  obtain ⟨x, hx⟩ := h.exists_line_eq a (y 1) (y 2) (y 0)
  refine ⟨!₂[x, y 1, y 2], ?_⟩
  rw [xShear, hx]
  simpa using (eq_vec3 y).symm

/-- The derivative of the profile of a shear in the direction of the first axis. -/
theorem fderiv_apply_line (h : IsXShearFamily g K) (a : P) (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g (a, q) (0, !₂[1, 0, 0]) = deriv (fun x : ℝ => g (a, !₂[x, q 1, q 2])) (q 0) := by
  have hL : HasDerivAt (fun x : ℝ => ((a, !₂[x, q 1, q 2]) : P × EuclideanSpace ℝ (Fin 3)))
      ((0 : P), (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) (q 0) := by
    have h1 : (fun x : ℝ => (!₂[x, q 1, q 2] : EuclideanSpace ℝ (Fin 3))) =
        fun x => x • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + !₂[0, q 1, q 2] := by
      funext x
      ext i
      fin_cases i <;> simp
    have h2 : HasDerivAt (fun x : ℝ => (!₂[x, q 1, q 2] : EuclideanSpace ℝ (Fin 3)))
        (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) (q 0) := by
      rw [h1]
      simpa using ((hasDerivAt_id (q 0)).smul_const
        (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add_const
          (!₂[0, q 1, q 2] : EuclideanSpace ℝ (Fin 3))
    exact (hasDerivAt_const (q 0) a).prodMk h2
  have hg : HasFDerivAt g (fderiv ℝ g (a, q)) (a, !₂[q 0, q 1, q 2]) := by
    rw [← eq_vec3]
    exact (h.contDiff.differentiable (by simp) _).hasFDerivAt
  exact (hg.comp_hasDerivAt (q 0) hL).deriv.symm

/-- **The inverses of a family of shears.**  The inverses of the shears of a smooth family,
with parameter on the line, depend smoothly on the parameter and the point. -/
theorem exists_contDiff_inverse {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsXShearFamily g K) :
    ∃ Θ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Θ ∧
      (∀ v q, Θ (v, xShear (fun q => g (v, q)) q) = q) ∧
      ∀ v q, xShear (fun q => g (v, q)) (Θ (v, q)) = q := by
  set F : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun p => (p.1, xShear (fun q => g (p.1, q)) p.2) with hFdef
  have hS := contDiff_xShear h.contDiff
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hS
  have hbij : Bijective F := by
    constructor
    · rintro ⟨v, q⟩ ⟨v', q'⟩ hpp
      obtain rfl : v = v' := congrArg Prod.fst hpp
      have hq : q = q' := h.injective_xShear v (congrArg Prod.snd hpp)
      rw [hq]
    · rintro ⟨v, y⟩
      obtain ⟨q, hq⟩ := h.surjective_xShear v y
      exact ⟨(v, q), Prod.ext rfl hq⟩
  have hd : ∀ p, Bijective (fderiv ℝ F p) := by
    intro p
    have hSd : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2) p :=
      hS.differentiable (by simp) p
    have hfd : fderiv ℝ F p = (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2)
          p) := by
      rw [hFdef, DifferentiableAt.fderiv_prodMk differentiableAt_fst hSd, fderiv_fst]
    -- the coordinates of the differential of the shear
    have hcoord : ∀ (i : Fin 3) (z : ℝ × EuclideanSpace ℝ (Fin 3)),
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2 i)
          p z =
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2)
          p z) i := by
      intro i z
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt).comp p
        hSd.hasFDerivAt
      have h2 : fderiv ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2 i) p =
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp (fderiv ℝ
            (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2) p) :=
        h1.fderiv
      rw [h2]
      rfl
    have hi : Injective (fderiv ℝ F p : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        ℝ × EuclideanSpace ℝ (Fin 3)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨w, k⟩ hwk
      change fderiv ℝ F p (w, k) = 0 at hwk
      rw [hfd] at hwk
      obtain rfl : w = 0 := congrArg Prod.fst hwk
      have hk : fderiv ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (p.1, q)) p.2) p
          ((0 : ℝ), k) = 0 := congrArg Prod.snd hwk
      have hlin : ∀ i : Fin 3, i ≠ 0 → k i = 0 := by
        intro i hi0
        have h1 := hcoord i ((0 : ℝ), k)
        rw [hk] at h1
        have h2 : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
            xShear (fun q => g (p.1, q)) p.2 i) =
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) := by
          funext p
          fin_cases i
          · exact absurd rfl hi0
          · simp
          · simp
        rw [h2, ContinuousLinearMap.fderiv] at h1
        simpa using h1
      have hk1 : k 1 = 0 := hlin 1 (by decide)
      have hk2 : k 2 = 0 := hlin 2 (by decide)
      have hk0 : k 0 = 0 := by
        have h1 := hcoord 0 ((0 : ℝ), k)
        rw [hk] at h1
        have h2 : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
            xShear (fun q => g (p.1, q)) p.2 0) = g := by
          funext p
          simp
        rw [h2] at h1
        have h3 : ((0 : ℝ), k) = k 0 • ((0 : ℝ), (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) := by
          refine Prod.ext (by simp) ?_
          ext i
          fin_cases i <;> simp [hk1, hk2]
        rw [h3, map_smul, h.fderiv_apply_line p.1 p.2] at h1
        have h4 := h.deriv_pos p.1 p.2
        have h5 : k 0 * deriv (fun x : ℝ => g (p.1, !₂[x, p.2 1, p.2 2])) (p.2 0) = 0 := by
          simpa using h1
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact h6
        · exact absurd h6 h4.ne'
      refine Prod.ext rfl ?_
      ext i
      fin_cases i
      · simpa using hk0
      · simpa using hk1
      · simpa using hk2
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.mpr hF) hbij (fun p => by rw [mfderiv_eq_fderiv]; exact hd p)
  refine ⟨fun p => (φ.symm p).2,
    contDiff_snd.comp (contMDiff_iff_contDiff.mp φ.symm.contMDiff), fun v q => ?_,
    fun v q => ?_⟩
  · have h1 : φ (v, q) = (v, xShear (fun q => g (v, q)) q) := by rw [hφ]
    change (φ.symm (v, xShear (fun q => g (v, q)) q)).2 = q
    rw [← h1, φ.symm_apply_apply]
  · have h1 : φ (φ.symm (v, q)) = (v, q) := φ.apply_symm_apply _
    rw [hφ] at h1
    have hv : (φ.symm (v, q)).1 = v := congrArg Prod.fst h1
    have h2 : xShear (fun q' => g ((φ.symm (v, q)).1, q')) (φ.symm (v, q)).2 = q :=
      congrArg Prod.snd h1
    rw [hv] at h2
    exact h2

end IsXShearFamily

/-! ### Constructions of families of shears -/

/-- The identity is a family of shears with any compact support. -/
theorem isXShearFamily_id {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsXShearFamily (fun z : P × EuclideanSpace ℝ (Fin 3) => z.2 0) K := by
  refine ⟨(contDiff_coord 0).comp contDiff_snd, hK, fun a q _ => rfl, fun a q => ?_⟩
  have h1 : (fun x : ℝ => ((a, (!₂[x, q 1, q 2] : EuclideanSpace ℝ (Fin 3))) :
      P × EuclideanSpace ℝ (Fin 3)).2 0) = fun x => x := by
    funext x
    simp
  rw [h1]
  simp

/-- A convex combination of two families of shears, with a smooth coefficient
depending on the parameter, is a family of shears. -/
theorem IsXShearFamily.convex {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g₀ g₁ : P × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (h₀ : IsXShearFamily g₀ K) (h₁ : IsXShearFamily g₁ K) {t : P → ℝ} (ht : ContDiff ℝ ∞ t)
    (ht01 : ∀ a, t a ∈ Icc (0 : ℝ) 1) :
    IsXShearFamily (fun z => (1 - t z.1) * g₀ z + t z.1 * g₁ z) K := by
  refine ⟨((contDiff_const.sub (ht.comp contDiff_fst)).mul h₀.contDiff).add
    ((ht.comp contDiff_fst).mul h₁.contDiff), h₀.isCompact, fun a q hq => ?_, fun a q => ?_⟩
  · change (1 - t a) * g₀ (a, q) + t a * g₁ (a, q) = q 0
    rw [h₀.eq_of_notMem a q hq, h₁.eq_of_notMem a q hq]
    ring
  · have d₀ : DifferentiableAt ℝ (fun x : ℝ => g₀ (a, !₂[x, q 1, q 2])) (q 0) :=
      (h₀.contDiff_line a (q 1) (q 2)).differentiable (by simp) _
    have d₁ : DifferentiableAt ℝ (fun x : ℝ => g₁ (a, !₂[x, q 1, q 2])) (q 0) :=
      (h₁.contDiff_line a (q 1) (q 2)).differentiable (by simp) _
    have hd : deriv (fun x : ℝ => (1 - t a) * g₀ (a, !₂[x, q 1, q 2]) +
        t a * g₁ (a, !₂[x, q 1, q 2])) (q 0) =
        (1 - t a) * deriv (fun x : ℝ => g₀ (a, !₂[x, q 1, q 2])) (q 0) +
          t a * deriv (fun x : ℝ => g₁ (a, !₂[x, q 1, q 2])) (q 0) := by
      rw [deriv_fun_add (d₀.const_mul _) (d₁.const_mul _), deriv_const_mul _ d₀,
        deriv_const_mul _ d₁]
    change 0 < deriv (fun x : ℝ => (1 - t a) * g₀ (a, !₂[x, q 1, q 2]) +
      t a * g₁ (a, !₂[x, q 1, q 2])) (q 0)
    rw [hd]
    have p₀ := h₀.deriv_pos a q
    have p₁ := h₁.deriv_pos a q
    obtain ⟨t0, t1⟩ := ht01 a
    rcases t1.lt_or_eq with hlt | heq
    · have h2 := mul_pos (sub_pos.2 hlt) p₀
      have h3 := mul_nonneg t0 p₁.le
      linarith
    · rw [heq]
      simpa using p₁

/-- The composition of two families of shears is a family of shears. -/
theorem IsXShearFamily.comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g₀ g₁ : P × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (h₀ : IsXShearFamily g₀ K) (h₁ : IsXShearFamily g₁ K) :
    IsXShearFamily (fun z => g₁ (z.1, xShear (fun q => g₀ (z.1, q)) z.2)) K := by
  refine ⟨h₁.contDiff.comp (contDiff_fst.prodMk (contDiff_xShear h₀.contDiff)), h₀.isCompact,
    fun a q hq => ?_, fun a q => ?_⟩
  · change g₁ (a, xShear (fun q => g₀ (a, q)) q) = q 0
    rw [h₀.xShear_of_notMem a hq]
    exact h₁.eq_of_notMem a q hq
  · have he : (fun x : ℝ => g₁ (a, xShear (fun q' => g₀ (a, q')) !₂[x, q 1, q 2])) =
        (fun y : ℝ => g₁ (a, !₂[y, q 1, q 2])) ∘ fun x : ℝ => g₀ (a, !₂[x, q 1, q 2]) := by
      funext x
      simp [xShear]
    change 0 < deriv (fun x : ℝ => g₁ (a, xShear (fun q' => g₀ (a, q')) !₂[x, q 1, q 2])) (q 0)
    rw [he, deriv_comp (q 0)
      ((h₁.contDiff_line a (q 1) (q 2)).differentiable (by simp) _)
      ((h₀.contDiff_line a (q 1) (q 2)).differentiable (by simp) _)]
    exact mul_pos (h₁.deriv_line_pos a _ (q 1) (q 2)) (h₀.deriv_pos a q)

/-- **Blends.**  Let `Φ` be an increasing diffeomorphism of the line which is the
identity outside `[-R, R]`, and `B` a smooth function with values in `[0, 1]` of the parameter
and of the last two coordinates, which vanishes when these are outside the compact set `K'`.
The convex combinations `(1 - B) x + B Φ x` are a family of shears with support in the box
`|x| ≤ R` over `K'`. -/
theorem isXShearFamily_blend {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ∀ x, 0 < deriv Φ x) {R : ℝ}
    (hΦR : ∀ x, R ≤ |x| → Φ x = x) {B : P × ℝ × ℝ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB01 : ∀ z, B z ∈ Icc (0 : ℝ) 1) {K' : Set (ℝ × ℝ)} (hK' : IsCompact K')
    (hBK : ∀ a y, y ∉ K' → B (a, y) = 0) :
    IsXShearFamily
      (fun z : P × EuclideanSpace ℝ (Fin 3) =>
        (1 - B (z.1, z.2 1, z.2 2)) * z.2 0 + B (z.1, z.2 1, z.2 2) * Φ (z.2 0))
      {q | |q 0| ≤ R ∧ (q 1, q 2) ∈ K'} := by
  have hBs : ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 3) => B (z.1, z.2 1, z.2 2) :=
    hB.comp (contDiff_fst.prodMk (((contDiff_coord 1).comp contDiff_snd).prodMk
      ((contDiff_coord 2).comp contDiff_snd)))
  have hx : ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 3) => z.2 0 :=
    (contDiff_coord 0).comp contDiff_snd
  refine ⟨((contDiff_const.sub hBs).mul hx).add (hBs.mul (hΦ.comp hx)), ?_, fun a q hq => ?_,
    fun a q => ?_⟩
  · -- the box is the image of a compact set
    have hc : IsCompact
        ((fun w : ℝ × ℝ × ℝ => (!₂[w.1, w.2.1, w.2.2] : EuclideanSpace ℝ (Fin 3))) ''
          (Icc (-R) R ×ˢ K')) :=
      (isCompact_Icc.prod hK').image
        (contDiff_vec3 contDiff_fst (contDiff_fst.comp contDiff_snd)
          (contDiff_snd.comp contDiff_snd)).continuous
    convert hc using 1
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(q 0, q 1, q 2), ⟨abs_le.1 h1, h2⟩, (eq_vec3 q).symm⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using abs_le.2 h1, by simpa using h2⟩
  · change (1 - B (a, q 1, q 2)) * q 0 + B (a, q 1, q 2) * Φ (q 0) = q 0
    by_cases h1 : |q 0| ≤ R
    · have h2 : (q 1, q 2) ∉ K' := fun h2 => hq ⟨h1, h2⟩
      rw [hBK a _ h2]
      ring
    · rw [hΦR (q 0) (not_le.1 h1).le]
      ring
  · have he : (fun x : ℝ => (fun z : P × EuclideanSpace ℝ (Fin 3) =>
        (1 - B (z.1, z.2 1, z.2 2)) * z.2 0 + B (z.1, z.2 1, z.2 2) * Φ (z.2 0))
        (a, !₂[x, q 1, q 2])) =
        fun x : ℝ => (1 - B (a, q 1, q 2)) * x + B (a, q 1, q 2) * Φ x := by
      funext x
      simp
    rw [he]
    have dΦ : DifferentiableAt ℝ Φ (q 0) := hΦ.differentiable (by simp) _
    have hd : deriv (fun x : ℝ => (1 - B (a, q 1, q 2)) * x + B (a, q 1, q 2) * Φ x) (q 0) =
        (1 - B (a, q 1, q 2)) + B (a, q 1, q 2) * deriv Φ (q 0) := by
      have h1 : HasDerivAt (fun x : ℝ => (1 - B (a, q 1, q 2)) * x + B (a, q 1, q 2) * Φ x)
          ((1 - B (a, q 1, q 2)) * 1 + B (a, q 1, q 2) * deriv Φ (q 0)) (q 0) :=
        ((hasDerivAt_id (q 0)).const_mul (1 - B (a, q 1, q 2))).add
          (dΦ.hasDerivAt.const_mul (B (a, q 1, q 2)))
      rw [h1.deriv, mul_one]
    rw [hd]
    obtain ⟨b0, b1⟩ := hB01 (a, q 1, q 2)
    have p := hΦ' (q 0)
    rcases b1.lt_or_eq with hlt | heq
    · have h3 := mul_nonneg b0 p.le
      linarith
    · rw [heq]
      simpa using p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

/-! ### Shears implanted through a wall chart -/

/-- **Shears implanted through a wall chart.**  A smooth family of shears of `ℝ³`
along the first coordinate with compact support is carried by a wall chart to a smooth family of
diffeomorphisms of the thickened surface, which fix the points outside the image of the support,
in particular the points over the boundary. -/
theorem IsWallChart.exists_diffeomorph_family_xShear [T2Space S] (hψ : IsWallChart o W e ψ)
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hg : IsXShearFamily g K) :
    ∃ Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × S × ℝ => Ξ z.1 z.2) ∧
      (∀ v q, Ξ v (ψ q) = ψ (xShear (fun q => g (v, q)) q)) ∧
      (∀ v x, x ∉ ψ '' K → Ξ v x = x) ∧ ∀ v x, x.1 ∈ I.boundary S → Ξ v x = x := by
  have h := hψ.isFibreChart
  obtain ⟨Θ, hΘ, hΘl, hΘr⟩ := hg.exists_contDiff_inverse
  have hΦK : ∀ v q, q ∉ K → xShear (fun q => g (v, q)) q = q := fun v q hq =>
    hg.xShear_of_notMem v hq
  have hΘK : ∀ v q, q ∉ K → Θ (v, q) = q := fun v q hq => by
    have h1 := hΘl v q
    rwa [hΦK v q hq] at h1
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => Fibred.implant ψ (xShear fun q => g (z.1, q)) z.2 :=
    h.contMDiff_implant (Φ := fun v => xShear fun q => g (v, q)) (contDiff_xShear hg.contDiff)
      hg.isCompact hΦK
  have hbwd : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => Fibred.implant ψ (fun q => Θ (z.1, q)) z.2 :=
    h.contMDiff_implant (Φ := fun v q => Θ (v, q)) hΘ hg.isCompact hΘK
  have hsec : ∀ v : ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      fun x : S × ℝ => (v, x) := fun v => contMDiff_const.prodMk contMDiff_id
  refine ⟨fun v =>
    { toFun := Fibred.implant ψ (xShear fun q => g (v, q))
      invFun := Fibred.implant ψ fun q => Θ (v, q)
      left_inv := fun x => ?_
      right_inv := fun x => ?_
      contMDiff_toFun := hfwd.comp (hsec v)
      contMDiff_invFun := hbwd.comp (hsec v) }, hfwd, fun v q => h.implant_apply _ q,
    fun v x hx => h.implant_of_notMem (hΦK v) hx, fun v x hx => ?_⟩
  · rw [h.implant_implant]
    by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [h.implant_apply]
      simp [hΘl]
    · simp [Fibred.implant, hr]
  · rw [h.implant_implant]
    by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [h.implant_apply]
      simp [hΘr]
    · simp [Fibred.implant, hr]
  · refine h.implant_of_notMem (hΦK v) ?_
    rintro ⟨q, -, rfl⟩
    have hb : ψ q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨hx, mem_univ _⟩
    exact ((I.prod 𝓘(ℝ, ℝ)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (h.isInteriorPoint q)

end Skein.KRel
