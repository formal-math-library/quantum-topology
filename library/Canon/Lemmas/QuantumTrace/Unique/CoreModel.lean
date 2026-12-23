/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.CoreCollared
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction
import Canon.Lemmas.Skein.PlaneChartBand
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.Wall.Ends

/-!
# The plane model of the cores of a collared tangle

Let a surface with one triangular face have global plane coordinates, and let the rectangles of a
parametrisation of a tangle of the surface be collared: near its two ends the core of a rectangle
runs over a collar line of the triangle at constant speed and at constant height.  Read in the
plane coordinates, with their heights, the cores are curves of `ℝ² × ℝ`; those of the rectangles
are defined on `[0, 1]` only, and prolonged beyond the two ends along the collar lines, at the
same speeds and heights, they become smooth on the whole line.  The curves so obtained are a
collared system of cores over the plane triangle (`Skein.IsCollaredCores`).

## Main statements

* `Skein.IsPlaneCoordinates.sameParam_of_core_eq`: parameters of the cores with the same plane
  shadow and the same height are the same point of the tangle.
* `Skein.IsPlaneCoordinates.deriv_prodMk_ne_zero`: the plane shadow and the height of a map
  into the thickened surface have a nonzero velocity along the first variable where the
  differential of the map is injective.
* `Skein.exists_isCollaredCores`: the plane model of the cores of a collared parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

open KRel Surface

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

section PlaneCoordinates

variable {K D : Set (EuclideanSpace ℝ (Fin 2))} {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)}

/-- Two parameters of the cores of a tangle with the same plane shadow and the same height are
the same point of the tangle. -/
theorem IsPlaneCoordinates.sameParam_of_core_eq (hpc : IsPlaneCoordinates K D par pl)
    {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hca : IsTangleParam (𝓡∂ 2) X c a) {κ κ' : Fin n ⊕ Fin m} {τ τ' : ℝ}
    (hτ : τ ∈ coreDom (n := n) (m := m) κ) (hτ' : τ' ∈ coreDom (n := n) (m := m) κ')
    (h1 : pl (core c a κ τ).1 = pl (core c a κ' τ').1)
    (h2 : (core c a κ τ).2 = (core c a κ' τ').2) : SameParam κ κ' τ τ' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3 : (core c a κ τ).1 = (core c a κ' τ').1 := by
    rw [← hpc.par_pl (core c a κ τ).1, ← hpc.par_pl (core c a κ' τ').1, h1]
  have h4 : core c a κ τ = core c a κ' τ' := Prod.ext h3 h2
  have h5 : Sum.elim c a κ (τ, 0) = Sum.elim c a κ' (τ', 0) := by
    rcases κ with i | j <;> rcases κ' with i' | j' <;> exact h4
  exact ((hca.1.elim_eq_iff hτ hτ' h0 h0).1 h5).1

/-- The curve of the plane coordinates and the height of a map of the plane into the thickened
surface, along a line of constant second variable, has a nonzero velocity where the
differential of the map is injective. -/
theorem IsPlaneCoordinates.deriv_prodMk_ne_zero
    (hpc : IsPlaneCoordinates K D par pl) {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hb : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b p)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p)) :
    deriv (fun τ => (pl (b (τ, p.2)).1, (b (τ, p.2)).2)) p.1 ≠ 0 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p :=
    hb.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (b p).1 :=
    (hpc.contMDiff_pl (b p).1).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (Prod.fst : S × ℝ → S) (b p) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : S × ℝ → ℝ) (b p) := mdifferentiableAt_snd
  -- the two components of the differential
  have e1 : ∀ w : ℝ × ℝ, fderiv ℝ (fun q => pl (b q).1) p w =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) pl (b p).1
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p w).1 := by
    intro w
    have h1 := mfderiv_comp p (hval.comp (b p) hfst) hmd
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun q => pl (b q).1) p w = _ := DFunLike.congr_fun h1 w
    rw [h2, mfderiv_comp (b p) hval hfst, mfderiv_fst]
    rfl
  have e2 : ∀ w : ℝ × ℝ, fderiv ℝ (fun q => (b q).2) p w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p w).2 := by
    intro w
    have h1 := mfderiv_comp p hsnd hmd
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun q => (b q).2) p w = _ := DFunLike.congr_fun h1 w
    rw [h2, mfderiv_snd]
    rfl
  -- the velocities of the two curves
  have hline : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd1 : DifferentiableAt ℝ (fun q => pl (b q).1) p :=
    mdifferentiableAt_iff_differentiableAt.1 ((hval.comp (b p) hfst).comp p hmd)
  have hd2 : DifferentiableAt ℝ (fun q => (b q).2) p :=
    mdifferentiableAt_iff_differentiableAt.1 (hsnd.comp p hmd)
  have d1 : HasDerivAt (fun τ => pl (b (τ, p.2)).1)
      (fderiv ℝ (fun q => pl (b q).1) p ((1 : ℝ), (0 : ℝ))) p.1 := by
    have hF : HasFDerivAt (fun q => pl (b q).1) (fderiv ℝ (fun q => pl (b q).1) p)
        ((fun τ : ℝ => (τ, p.2)) p.1) := hd1.hasFDerivAt
    exact hF.comp_hasDerivAt p.1 hline
  have d2 : HasDerivAt (fun τ => (b (τ, p.2)).2)
      (fderiv ℝ (fun q => (b q).2) p ((1 : ℝ), (0 : ℝ))) p.1 := by
    have hF : HasFDerivAt (fun q => (b q).2) (fderiv ℝ (fun q => (b q).2) p)
        ((fun τ : ℝ => (τ, p.2)) p.1) := hd2.hasFDerivAt
    exact hF.comp_hasDerivAt p.1 hline
  rw [(d1.prodMk d2).deriv]
  intro hcon
  have hz1 := congrArg Prod.fst hcon
  have hz2 := congrArg Prod.snd hcon
  simp only [Prod.fst_zero, Prod.snd_zero] at hz1 hz2
  rw [e1] at hz1
  rw [e2] at hz2
  have h1 := hpc.injective_mfderiv_pl (b p).1 (hz1.trans (map_zero _).symm)
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p ((1 : ℝ), (0 : ℝ)) = 0 :=
    Prod.ext h1 hz2
  have h2 := hinj (hw.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h2)

end PlaneCoordinates

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The point of a collar line, in plane coordinates, is a smooth function of any smooth
function of a parameter put for the distance from the side. -/
theorem contDiff_collarPlane (k : Fin 3) (t : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun τ => collarPlane k t (φ τ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : ℝ => collarPoint k t u i := by
    intro i
    unfold collarPoint
    split_ifs <;> fun_prop
  unfold collarPlane
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc 1).comp hφ
  · exact (hc 2).comp hφ

/-- **The plane model of the cores of a collared parametrisation.**  Over a surface with one
face and global plane coordinates `pl`, the cores of a parametrisation of a tangle whose
rectangles are collared (the collar data `k`, `t`, `c₀`, `h₀`, `δ`, `ρ`) are read in the plane
coordinates by a collared system of curves of `ℝ² × ℝ`. -/
theorem exists_isCollaredCores [Subsingleton F]
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {f : Fin m → F}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpc : IsPlaneCoordinates Surface.openPlaneTriangle
      (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) par pl)
    (hpl : ∀ (f : F) (x : Surface.idealTriangle),
      pl (lam.faceMap f x) = Surface.triangleToPlane x)
    {k : Fin m → Bool → Fin 3} {t c₀ h₀ : Fin m → Bool → ℝ} {δ ρ : ℝ} (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 4)
    (hc : ∀ j b, 0 < c₀ j b ∧ c₀ j b * δ < t j b ∧ t j b < 1)
    (hne : ∀ j b j' b', f j = f j' → k j b = k j' b' → t j b = t j' b' → j = j' ∧ b = b')
    (hcollar : ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        a j (τ, s) = (lam.arcCurve (f j)
          (fun τ' => Surface.collarPoint (k j b) (t j b) (c₀ j b * |τ' - endParam b|)) τ,
          h₀ j b + ρ * s)) :
    ∃ G : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsCollaredCores G k t c₀ h₀ δ ∧
        ∀ κ, ∀ τ ∈ coreDom (n := n) (m := m) κ,
          G κ τ = (pl (core c a κ τ).1, (core c a κ τ).2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the core of a rectangle near its ends
  have hend : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      (pl (a j (τ, 0)).1, (a j (τ, 0)).2) =
        (collarPlane (k j b) (t j b) (c₀ j b * |τ - endParam b|), h₀ j b) := by
    intro j b τ hτ hle
    obtain ⟨hc0, hct, ht1⟩ := hc j b
    have h1 : c₀ j b * |τ - endParam b| ≤ c₀ j b * δ := mul_le_mul_of_nonneg_left hle hc0.le
    have hmem : collarPoint (k j b) (t j b) (c₀ j b * |τ - endParam b|) ∈ idealTriangle :=
      collarPoint_mem_idealTriangle (k j b) (lt_of_le_of_lt (mul_nonneg hc0.le hδ.le) hct) ht1
        (mul_nonneg hc0.le (abs_nonneg _)) (h1.trans hct.le)
    have h2 := hcollar j b τ hτ hle 0 h0
    refine Prod.ext ?_ ?_
    · rw [congrArg Prod.fst h2]
      show pl (lam.arcCurve (f j)
        (fun τ' => collarPoint (k j b) (t j b) (c₀ j b * |τ' - endParam b|)) τ) = _
      rw [lam.arcCurve_of_mem (f j)
        (x := fun τ' => collarPoint (k j b) (t j b) (c₀ j b * |τ' - endParam b|)) hmem, hpl]
      rfl
    · rw [congrArg Prod.snd h2]
      show h₀ j b + ρ * 0 = h₀ j b
      ring
  -- the prolonged curves
  set A₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun j τ =>
    (collarPlane (k j false) (t j false) (c₀ j false * τ), h₀ j false) with hA₀
  set A₁ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun j τ =>
    (collarPlane (k j true) (t j true) (c₀ j true * (1 - τ)), h₀ j true) with hA₁
  set B : Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun j τ =>
    (pl (a j (τ, 0)).1, (a j (τ, 0)).2) with hB
  set G : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Sum.elim (fun i τ => (pl (c i (τ, 0)).1, (c i (τ, 0)).2))
      (fun j τ => if τ ≤ 0 then A₀ j τ else if 1 ≤ τ then A₁ j τ else B j τ)
    with hG
  have hGdef : ∀ j τ, G (Sum.inr j) τ =
      if τ ≤ 0 then A₀ j τ else if 1 ≤ τ then A₁ j τ else B j τ := fun j τ => rfl
  have hfalse : ∀ j τ, τ ≤ δ → G (Sum.inr j) τ = A₀ j τ := by
    intro j τ hτ
    by_cases h1 : τ ≤ 0
    · rw [hGdef, if_pos h1]
    · have h2 : ¬ (1 : ℝ) ≤ τ := by linarith
      have h3 := hend j false τ ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
        (by rw [endParam, cond_false, sub_zero, abs_of_pos (not_le.1 h1)]; exact hτ)
      rw [endParam, cond_false, sub_zero, abs_of_pos (not_le.1 h1)] at h3
      rw [hGdef, if_neg h1, if_neg h2]
      exact h3
  have htrue : ∀ j τ, 1 - δ ≤ τ → G (Sum.inr j) τ = A₁ j τ := by
    intro j τ hτ
    have h1 : ¬ τ ≤ 0 := by linarith
    by_cases h2 : (1 : ℝ) ≤ τ
    · rw [hGdef, if_neg h1, if_pos h2]
    · have h4 : |τ - 1| = 1 - τ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
      have h3 := hend j true τ ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
        (by rw [endParam, cond_true, h4]; linarith)
      rw [endParam, cond_true, h4] at h3
      rw [hGdef, if_neg h1, if_neg h2]
      exact h3
  have hmid : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, G (Sum.inr j) τ = B j τ := by
    intro j τ hτ
    rcases le_or_gt τ δ with h1 | h1
    · have h3 := hend j false τ hτ
        (by rw [endParam, cond_false, sub_zero, abs_of_nonneg hτ.1]; exact h1)
      rw [endParam, cond_false, sub_zero, abs_of_nonneg hτ.1] at h3
      exact (hfalse j τ h1).trans h3.symm
    · rcases le_or_gt (1 - δ) τ with h2 | h2
      · have h4 : |τ - 1| = 1 - τ := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]
        have h3 := hend j true τ hτ (by rw [endParam, cond_true, h4]; linarith)
        rw [endParam, cond_true, h4] at h3
        exact (htrue j τ h2).trans h3.symm
      · have h5 : ¬ τ ≤ 0 := by linarith
        have h6 : ¬ (1 : ℝ) ≤ τ := by linarith
        rw [hGdef, if_neg h5, if_neg h6]
  have hcoreG : ∀ κ, ∀ τ ∈ coreDom (n := n) (m := m) κ,
      G κ τ = (pl (core c a κ τ).1, (core c a κ τ).2) := by
    rintro (i | j) τ hτ
    · rfl
    · exact hmid j τ hτ
  -- smoothness
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun τ : ℝ => (τ, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hpair : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      fun q : S × ℝ => (pl q.1, q.2) :=
    (hpc.contMDiff_pl.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hA₀s : ∀ j, ContDiff ℝ ∞ (A₀ j) := fun j =>
    (contDiff_collarPlane _ _ (contDiff_const.mul contDiff_id)).prodMk contDiff_const
  have hA₁s : ∀ j, ContDiff ℝ ∞ (A₁ j) := fun j =>
    (contDiff_collarPlane _ _ (contDiff_const.mul (contDiff_const.sub contDiff_id))).prodMk
      contDiff_const
  have hbandnhds : ∀ τ₀ ∈ Ioo (0 : ℝ) 1, bandRect ∈ 𝓝 ((τ₀, 0) : ℝ × ℝ) := fun τ₀ hτ₀ =>
    prod_mem_nhds (Icc_mem_nhds hτ₀.1 hτ₀.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  have hBs : ∀ j, ∀ τ₀ ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ (B j) τ₀ := by
    intro j τ₀ hτ₀
    have hat : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun τ : ℝ => a j (τ, 0)) τ₀ :=
      ContMDiffAt.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) τ₀
        ((hca.1.2.1 j).contMDiffAt (hbandnhds τ₀ hτ₀)) (hline τ₀)
    exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (f := fun τ : ℝ => a j (τ, 0)) τ₀ (hpair _) hat)
  have hGB : ∀ j, ∀ τ₀ ∈ Ioo (0 : ℝ) 1, G (Sum.inr j) =ᶠ[𝓝 τ₀] B j := by
    intro j τ₀ hτ₀
    filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ using hmid j τ ⟨hτ.1.le, hτ.2.le⟩
  have hGs : ∀ κ, ContDiff ℝ ∞ (G κ) := by
    rintro (i | j)
    · exact contMDiff_iff_contDiff.1 ((hpair.comp (hca.1.1.1 i)).comp hline)
    · refine contDiff_iff_contDiffAt.2 fun τ₀ => ?_
      rcases lt_or_ge τ₀ δ with h1 | h1
      · refine (hA₀s j).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h1] with τ hτ using hfalse j τ (le_of_lt hτ)
      · rcases lt_or_ge (1 - δ) τ₀ with h2 | h2
        · refine (hA₁s j).contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds h2] with τ hτ using htrue j τ (le_of_lt hτ)
        · have hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          exact (hBs j τ₀ hτ₀).congr_of_eventuallyEq (hGB j τ₀ hτ₀)
  -- interior points and boundary points in barycentric coordinates
  have hint : ∀ s : S, s ∉ (𝓡∂ 2).boundary S → ∀ i, 0 < planeToTriangle (pl s) i := by
    intro s hs
    by_contra hcon
    exact hs ((hpc.mem_boundary_iff s).2 hcon)
  refine ⟨G, ⟨hGs, fun i τ => ?_, fun i τ => ?_, fun j τ hτ => ?_, fun i τ => ?_,
    fun j τ hτ => ?_, hδ, hδ4, fun j b => (hc j b).1, fun j b => (hc j b).2.1,
    fun j b => (hc j b).2.2, hfalse, htrue, fun j b j' b' => hne j b j' b' (Subsingleton.elim _ _),
    fun κ κ' τ τ' hτ hτ' heq => ?_⟩, hcoreG⟩
  · -- the closed cores are periodic
    show (pl (c i (τ + 1, 0)).1, (c i (τ + 1, 0)).2) = (pl (c i (τ, 0)).1, (c i (τ, 0)).2)
    rw [hca.1.1.2.1 i τ 0]
  · -- the closed cores are regular
    exact hpc.deriv_prodMk_ne_zero (b := c i) (p := (τ, 0)) ((hca.1.1.1 i) (τ, 0))
      (hca.1.1.2.2.1 i τ 0 (by simp))
  · -- the cores of the rectangles are regular
    rw [(hGB j τ hτ).deriv_eq]
    have hp : ((τ, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨hτ.1.le, hτ.2.le⟩, h0⟩
    have hinj := hca.1.2.2.1 j (τ, 0) hp
    rw [mfderivWithin_of_mem_nhds (hbandnhds τ hτ)] at hinj
    exact hpc.deriv_prodMk_ne_zero (b := a j) (p := (τ, 0))
      ((hca.1.2.1 j).contMDiffAt (hbandnhds τ hτ)) hinj
  · -- the closed cores stay in the open triangle
    refine hint _ fun hmem => ?_
    have h1 : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c i (τ, 0)) :=
      hca.1.1.2.2.2.2 i τ 0 (by simp)
    exact (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h1
      ((mem_boundary_prod_iff _).2 hmem)
  · -- the cores of the rectangles stay in the open triangle away from the ends
    have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hmid j τ hτ01]
    refine hint _ fun hmem => ?_
    have h1 := (hca.1.2.2.2.2.1 j (τ, 0) ⟨hτ01, h0⟩).1 ((mem_boundary_prod_iff _).2 hmem)
    rcases h1 with h1 | h1
    · have : τ = 0 := h1
      linarith [hτ.1]
    · have : τ = 1 := h1
      linarith [hτ.2]
  · -- the cores are embedded
    rw [hcoreG κ τ hτ, hcoreG κ' τ' hτ'] at heq
    exact (sameParam_iff_corePeriod κ κ' τ τ').1
      (hpc.sameParam_of_core_eq hca hτ hτ' (Prod.ext_iff.1 heq).1 (Prod.ext_iff.1 heq).2)

end Skein
