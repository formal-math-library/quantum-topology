/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Carries
import Canon.Lemmas.StableMappingClass.Bridge.CollarGermIsotopy

/-!
# Germs of diffeomorphisms of a collar that carry vectors along the levels

Some vectors are given that are tangent to the base of a collar, and a germ of diffeomorphism along
its end carries them along the levels.  Then this germ is a quotient of the ends of two isotopies
that carry them as well.

## Main definitions

* `Supplements.GraphHQFT.levelwise`: vectors along the levels of a collar.

## Main results

* `Supplements.GraphHQFT.exists_isCollarIsotopy_carries`: the isotopies.
-/

open Set Filter Topology Function Manifold StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- The vectors `f`, which are tangent to the base of a collar, along its levels. -/
def levelwise (f : N → Set F) (p : EuclideanHalfSpace 1 × N) : Set (EuclideanSpace ℝ (Fin 1) × F) :=
  {v | v.1 = 0 ∧ v.2 ∈ f p.2}

/-- The differential of a function on a collar along its levels. -/
theorem mfderiv_level {A : EuclideanHalfSpace 1 × N → ℝ} {q : EuclideanHalfSpace 1 × N}
    (hA : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ) A q) (v : F) :
    (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) A q : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) =
      (mfderiv J 𝓘(ℝ) (fun y => A (q.1, y)) q.2 : F →L[ℝ] ℝ) v := by
  have h := mfderiv_comp (I := J) (I' := (𝓡∂ 1).prod J) (f := fun y : N => (q.1, y)) q.2 hA
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mfderiv_prod_right] at h
  exact (DFunLike.congr_fun h v).symm

/-- A function that is constant to first order along a vector, read off at every height in another
way, stays so. -/
theorem mfderiv_level_eq_zero {A B : EuclideanHalfSpace 1 × N → ℝ} {q : EuclideanHalfSpace 1 × N}
    (hA : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ) A q)
    (hB : MDifferentiableAt ((𝓡∂ 1).prod J) 𝓘(ℝ) B q) {l : ℝ → ℝ} (hl : Differentiable ℝ l)
    (h : ∀ y, B (q.1, y) = l (A (q.1, y))) {v : F}
    (h₀ : (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) A q : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) = 0) :
    (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) B q : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) = 0 := by
  let L : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) l (A (q.1, q.2))
  have h₁ := mfderiv_comp (I := J) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) (f := fun y => A (q.1, y)) (g := l)
    q.2 (hl _).mdifferentiableAt (hA.comp (f := fun y => (q.1, y)) q.2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  rw [mfderiv_level hB, show (fun y => B (q.1, y)) = l ∘ fun y => A (q.1, y) from funext h]
  refine (DFunLike.congr_fun h₁ v).trans ((congrArg L ?_).trans (map_zero L))
  exact (mfderiv_level hA v).symm.trans h₀

/-- A map of a collar that keeps the levels, and is a slice of a map that carries vectors along the
levels, carries them as well. -/
theorem carriesAt_of_fst {P g : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N} {f : N → Set F}
    {q : EuclideanHalfSpace 1 × N} {r : EuclideanHalfSpace 1}
    (hP : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) P q) (h₁ : ∀ q, (P q).1 = q.1)
    (h₂ : ∀ y, (P (q.1, y)).2 = (g (r, y)).2)
    (hg : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) g (r, q.2))
    (h : CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) g (r, q.2)) :
    CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) P q := by
  let L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) g (r, q.2)
  have h₃ : ∀ v, (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) P q :
      EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F) (0, v) =
        (0, (L (0, v)).2) := by
    intro v
    refine (mfderiv_apply_inr_of_fst_eq hP h₁ v).trans (Prod.ext rfl ?_)
    have h₄ : HasMFDerivAt ((𝓡∂ 1).prod J) J (fun p => (g p).2) (r, q.2)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) F).comp L) :=
      (hasMFDerivAt_snd (g (r, q.2))).comp _ hg.hasMFDerivAt
    have h₅ := mfderiv_comp (I := J) (I' := (𝓡∂ 1).prod J) (I'' := J)
      (f := fun y : N => (r, y)) (g := fun p => (g p).2) q.2 h₄.mdifferentiableAt
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [mfderiv_prod_right, h₄.mfderiv] at h₅
    rw [show (fun y => (P (q.1, y)).2) = (fun p => (g p).2) ∘ fun y => (r, y) from funext h₂]
    exact DFunLike.congr_fun h₅ v
  have h₆ : (P q).2 = (g (r, q.2)).2 := h₂ q.2
  have h₇ : L '' levelwise f (r, q.2) = levelwise f (g (r, q.2)) := h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨v₁, v⟩, ⟨rfl : v₁ = 0, hv⟩, rfl⟩
    have h₈ : L (0, v) ∈ levelwise f (g (r, q.2)) := h₇ ▸ ⟨_, ⟨rfl, hv⟩, rfl⟩
    rw [h₃]
    exact ⟨rfl, h₆ ▸ h₈.2⟩
  · rintro ⟨w₁, w⟩ ⟨rfl : w₁ = 0, hw⟩
    obtain ⟨⟨v₁, v⟩, ⟨rfl : v₁ = 0, hv⟩, hvw⟩ : ((0, w) : EuclideanSpace ℝ (Fin 1) × F) ∈
      L '' levelwise f (r, q.2) := h₇ ▸ ⟨rfl, h₆ ▸ hw⟩
    exact ⟨(0, v), ⟨rfl, hv⟩, by rw [h₃, hvw]⟩

/-- A map of a collar that keeps the points of the base, and whose height does not change along the
given vectors, carries these vectors. -/
theorem carriesAt_of_snd {Ψ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N} {f : N → Set F}
    {B : EuclideanHalfSpace 1 × N → ℝ} {q : EuclideanHalfSpace 1 × N}
    (hΨ : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ q) (h₁ : ∀ q, (Ψ q).2 = q.2)
    (h₂ : ∀ q, halfLineCoord (Ψ q).1 = B q)
    (h : ∀ v ∈ f q.2, (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) B q :
      EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) = 0) :
    CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) Ψ q := by
  let L : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F :=
    mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) Ψ q
  have h₃ : ∀ v ∈ f q.2, L (0, v) = (0, v) := fun v hv => by
    have h₄ := ((hasMFDerivAt_halfLineCoord (Ψ q).1).comp _
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := J) (Ψ q))).comp _ hΨ.hasMFDerivAt
    obtain rfl : (halfLineCoord ∘ Prod.fst) ∘ Ψ = B := funext h₂
    refine Prod.ext (PiLp.ext fun i => ?_) (mfderiv_apply_snd_of_snd_eq hΨ h₁ (0, v))
    rw [Subsingleton.elim i 0]
    exact (DFunLike.congr_fun h₄.mfderiv (0, v)).symm.trans (h v hv)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨v₁, v⟩, ⟨rfl : v₁ = 0, hv⟩, rfl⟩
    exact (h₃ v hv).symm ▸ ⟨rfl, (h₁ q).symm ▸ hv⟩
  · rintro ⟨w₁, w⟩ ⟨rfl : w₁ = 0, hw⟩
    have hw : w ∈ f q.2 := h₁ q ▸ hw
    exact ⟨(0, w), ⟨rfl, hw⟩, h₃ w hw⟩

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N] [CompactSpace N]

/-- **Extension of heights.**  Let `h` be a local diffeomorphism near the end of a collar that fixes
the end and carries some vectors along the levels to such vectors.  Its height is, near the end,
that of a function which increases along the half lines, is the height itself far out, and is
constant along these vectors. -/
theorem exists_height
    {h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {V : Set (EuclideanHalfSpace 1 × N)} (hV : IsOpen V) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y)) {f : N → Set F}
    (hf : ∀ q ∈ V, ∀ v ∈ f q.2, ((mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) h q :
      EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F) (0, v)).1 = 0) :
    ∃ (A : EuclideanHalfSpace 1 × N → ℝ) (ε R : ℝ), 0 < ε ∧
      ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A ∧ (∀ q, 0 ≤ A q) ∧
      (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < ε → A q = halfLineCoord (h q).1) ∧
      (∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → A q = halfLineCoord q.1) ∧
      (∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s) ∧
      ∀ q : EuclideanHalfSpace 1 × N, ∀ v ∈ f q.2, (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) A q :
        EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) = 0 := by
  obtain ⟨δ, hδ, hmemV, -, hderiv⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  set c : ℝ := δ / 4 with hcdef
  have hc : 0 < c := by positivity
  have hcδ : 2 * c < δ := by linarith
  obtain ⟨τ, hτsm, hτid, hτ01, hτfar, hτfar', hτnn, hτle⟩ := exists_plateau hc
  -- the half-line coordinate of `h`, at the level `τ s`
  set κ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (τ (halfLineCoord q.1)), q.2) with hκ
  have hκV : ∀ q, κ q ∈ V := fun q => hmemV _ (by
    simp only [hκ]
    rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
    exact lt_of_le_of_lt (hτle _) hcδ)
  have hκsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ κ :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => hτnn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
  set a : EuclideanHalfSpace 1 × N → ℝ := fun q => halfLineCoord (h (κ q)).1 with ha
  have hasm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ a := fun q =>
    contMDiff_halfLineCoord.contMDiffAt.comp q (contMDiffAt_fst.comp q
      (ContMDiffAt.comp (g := h) q (hh _ (hκV q)).contMDiffAt (hκsm q)))
  set D : EuclideanHalfSpace 1 × N → ℝ := fun q => a q - τ (halfLineCoord q.1) with hD
  have hcoord : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  have hDsm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ D := hasm.sub (hτsm.contMDiff.comp hcoord)
  -- bounds, and a slowly varying step
  have hcont2 : Continuous fun y : N => |D (halfLineMk (2 * c), y)| :=
    (hDsm.continuous.comp (continuous_const.prodMk continuous_id)).abs
  obtain ⟨K₀, hK₀⟩ := (isCompact_range hcont2).bddAbove
  set K : ℝ := max K₀ 0 with hKdef
  have hK : ∀ y, |D (halfLineMk (2 * c), y)| ≤ K := fun y =>
    (hK₀ ⟨y, rfl⟩).trans (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (((SmoothReparam.contDiff_step 0 1).continuous_deriv (by simp)).abs.continuousOn)
  set B : ℝ := max B₀ 0 with hBdef
  have hB : ∀ t, |deriv (SmoothReparam.step 0 1) t| ≤ B := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rcases not_and_or.1 ht with h | h
      · rw [SmoothReparam.deriv_step_of_le zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
      · rw [SmoothReparam.deriv_step_of_ge zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
  set L : ℝ := B * K + 1 with hLdef
  have hL : 0 < L := by
    have : 0 ≤ B * K := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  set χ : ℝ → ℝ := fun s => SmoothReparam.step 0 1 ((s - 2 * c) / L) with hχ
  have hχsm : ContDiff ℝ ∞ χ :=
    (SmoothReparam.contDiff_step 0 1).comp ((contDiff_id.sub contDiff_const).div_const L)
  have hχ0 : ∀ s, s ≤ 2 * c → χ s = 0 := fun s hs =>
    SmoothReparam.step_of_le zero_lt_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hχ1 : ∀ s, 2 * c + L ≤ s → χ s = 1 := fun s hs =>
    SmoothReparam.step_of_ge zero_lt_one (by rw [le_div_iff₀ hL]; linarith)
  have hχd : ∀ s, HasDerivAt χ (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - 2 * c) / L) (1 / L) s :=
      ((hasDerivAt_id s).sub_const (2 * c)).div_const L
    have h2 := (SmoothReparam.hasDerivAt_step 0 1 ((s - 2 * c) / L)).comp s h1
    rw [mul_one_div] at h2
    exact h2
  set A : EuclideanHalfSpace 1 × N → ℝ :=
    fun q => halfLineCoord q.1 + (1 - χ (halfLineCoord q.1)) * D q with hA
  have hAsm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A :=
    hcoord.add ((contMDiff_const.sub (hχsm.contMDiff.comp hcoord)).mul hDsm)
  have ha0 : ∀ y, a (halfLineMk 0, y) = 0 := fun y => by
    simp only [ha, hκ]
    rw [halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le, hfix y,
      halfLineCoord_mk_of_nonneg le_rfl]
  have hA0 : ∀ y, A (halfLineMk 0, y) = 0 := fun y => by
    simp only [hA, hD]
    rw [ha0 y, halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le]
    ring
  have hnear : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < c →
      A q = halfLineCoord (h q).1 := by
    intro q hq
    simp only [hA, hD, ha, hκ]
    rw [hτid _ hq.le, halfLineMk_coord, hχ0 _ (by linarith)]
    ring
  have hdpos : ∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s := by
    intro y s hs
    set α : ℝ → ℝ := fun u => halfLineCoord (h (halfLineMk u, y)).1 with hα
    have hev : (fun s' => A (halfLineMk s', y)) =ᶠ[𝓝 s]
        fun s' => s' + (1 - χ s') * (α (τ s') - τ s') := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [hA, hD, ha, hκ, hα]
      rw [halfLineCoord_mk_of_nonneg hs'.le]
    rw [hev.deriv_eq]
    have hτs : τ s ∈ Ioo 0 δ := by
      refine ⟨?_, lt_of_le_of_lt (hτle s) hcδ⟩
      rcases le_or_gt s c with hsc | hsc
      · rwa [hτid s hsc]
      · have hmono : Monotone τ :=
          monotone_of_deriv_nonneg (hτsm.differentiable (by simp)) fun u => (hτ01 u).1
        have := hmono hsc.le
        rw [hτid c le_rfl] at this
        linarith
    have hαpos : 0 < deriv α (τ s) := hderiv y _ hτs
    have hαd : HasDerivAt α (deriv α (τ s)) (τ s) :=
      (differentiableAt_of_deriv_ne_zero hαpos.ne').hasDerivAt
    have hτd : HasDerivAt τ (deriv τ s) s :=
      ((hτsm.differentiable (by simp)) s).hasDerivAt
    have hsum : HasDerivAt (fun s' => s' + (1 - χ s') * (α (τ s') - τ s'))
        (1 + (-(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) +
          (1 - χ s) * (deriv α (τ s) * deriv τ s - deriv τ s))) s :=
      (hasDerivAt_id s).add (((hχd s).const_sub 1).mul ((hαd.comp s hτd).sub hτd))
    rw [hsum.deriv]
    rcases le_or_gt s (2 * c) with hsc | hsc
    · rw [hχ0 s hsc, SmoothReparam.deriv_step_of_le zero_lt_one
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
      obtain ⟨h1, h2⟩ := hτ01 s
      simp only [zero_div, neg_zero, zero_mul, zero_add, sub_zero, one_mul]
      rcases eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; simp
      · nlinarith [mul_pos hαpos h3]
    · rw [hτfar' s hsc.le, mul_zero, sub_zero, mul_zero, add_zero]
      have hDK : |α (τ s) - τ s| ≤ K := by
        have := hK y
        simp only [hD, ha, hκ] at this
        rw [halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * c)] at this
        rw [hτfar s hsc.le]
        exact this
      have h4 : |deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s)| ≤ B * K := by
        rw [abs_mul]
        exact mul_le_mul (hB _) hDK (abs_nonneg _) (le_max_right _ _)
      have h5 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) < L := by
        have := le_abs_self (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s))
        linarith
      have h6 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L < 1 :=
        (div_lt_one hL).2 h5
      have h7 : -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) =
          -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L) := by ring
      rw [h7]
      linarith
  refine ⟨A, c, 2 * c + L, hc, hAsm, fun q => ?_, hnear, fun q hq => ?_, hdpos, ?_⟩
  · have hmono : StrictMonoOn (fun s : ℝ => A (halfLineMk s, q.2)) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (hAsm.continuous.comp (continuous_halfLineMk.prodMk continuous_const)).continuousOn (by
          rw [interior_Ici]
          exact fun s hs => hdpos q.2 s hs)
    have h1 := hmono.monotoneOn self_mem_Ici (halfLineCoord_nonneg q.1)
      (halfLineCoord_nonneg q.1)
    simp only [hA0, halfLineMk_coord] at h1
    exact h1
  · simp only [hA]
    rw [hχ1 _ hq]
    ring
  · intro q v hv
    have hd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) h (κ q) :=
      (hh _ (hκV q)).mdifferentiableAt (by simp)
    have hB := ((hasMFDerivAt_halfLineCoord (h (κ q)).1).comp _
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := J) (h (κ q)))).comp _ hd.hasMFDerivAt
    have h₁ : (mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ) a q : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] ℝ) (0, v) =
        0 := by
      refine (mfderiv_level ((hasm q).mdifferentiableAt (by simp)) v).trans
        ((mfderiv_level hB.mdifferentiableAt v).symm.trans ?_)
      refine (DFunLike.congr_fun hB.mfderiv (0, v)).trans ?_
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) (hf _ (hκV q) v hv)
    exact mfderiv_level_eq_zero ((hasm q).mdifferentiableAt (by simp))
      ((hAsm q).mdifferentiableAt (by simp)) (l := fun r => halfLineCoord q.1 +
        (1 - χ (halfLineCoord q.1)) * (r - τ (halfLineCoord q.1))) (by fun_prop) (fun _ => rfl) h₁

variable [T2Space N]

/-- **A germ of diffeomorphism along the end of a collar that carries vectors along the levels** is,
near the end, the end of an isotopy followed by the inverse of the end of another, where all stages
of both isotopies carry these vectors. -/
theorem exists_isCollarIsotopy_carries
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x)) {f : N → Set F}
    (hgf : ∀ p ∈ U, CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) g p)
    (hhf : ∀ q ∈ V, ∀ v ∈ f q.2, ((mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) h q :
      EuclideanSpace ℝ (Fin 1) × F →L[ℝ] EuclideanSpace ℝ (Fin 1) × F) (0, v)).1 = 0) :
    ∃ (Φ Ψ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧ IsCollarIsotopy Φ R ∧
      IsCollarIsotopy Ψ R ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Ψ 1 (g p) = Φ 1 p) ∧
      ∀ t p, CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) (Φ t) p ∧
        CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) (Ψ t) p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  obtain ⟨δV, hδV, hVmem, hVbij, -⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd, hAf⟩ :=
    exists_height hV hV0 hh hfix hhf
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  have hcoord : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  -- the inward derivative of the height is positive
  have hApos : ∀ y : N, (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, y))
      (halfLineMk 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro y
    refine lt_of_le_of_ne (mfderiv_single_nonneg
      (((hAsm _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
      (hA0 y) fun p => hAnn _) (Ne.symm ?_)
    refine (injective_mfderiv_prodMk_halfLineMk_iff hAsm hAnn y).1 ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < εA} :=
      isOpen_lt hcoord.continuous continuous_const
    have hev : (fun q : EuclideanHalfSpace 1 × N => (halfLineMk (A q), q.2)) =ᶠ[𝓝 (halfLineMk 0, y)]
        fun p => ((h p).1, p.2) := by
      filter_upwards [hopen.mem_nhds (show halfLineCoord ((halfLineMk 0, y) :
        EuclideanHalfSpace 1 × N).1 < εA by rwa [hzero])] with p hp
      simp only [hAnear p hp, halfLineMk_coord]
    rw [hev.mfderiv_eq]
    exact (hVbij _ (by rwa [hzero])).1
  -- the height at time `t`
  set B : ℝ → EuclideanHalfSpace 1 × N → ℝ :=
    fun t q => (1 - SmoothReparam.step 0 1 t) * halfLineCoord q.1 +
      SmoothReparam.step 0 1 t * A q with hB
  have hσ : ∀ t, 0 ≤ SmoothReparam.step 0 1 t ∧ SmoothReparam.step 0 1 t ≤ 1 := fun t =>
    ⟨SmoothReparam.step_nonneg _ _ _, SmoothReparam.step_le_one _ _ _⟩
  have hBnn : ∀ t q, 0 ≤ B t q := fun t q => add_nonneg
    (mul_nonneg (sub_nonneg.2 (hσ t).2) (halfLineCoord_nonneg _))
    (mul_nonneg (hσ t).1 (hAnn q))
  have hB0 : ∀ t y, B t (halfLineMk 0, y) = 0 := fun t y => by
    simp only [hB, hA0, hzero, mul_zero, add_zero]
  have hBfar : ∀ t (q : EuclideanHalfSpace 1 × N), RA ≤ halfLineCoord q.1 →
      B t q = halfLineCoord q.1 := fun t q hq => by
    simp only [hB, hAfar q hq]
    ring
  have hBsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ (B t) := fun t =>
    (contMDiff_const.mul hcoord).add (contMDiff_const.mul hAsm)
  have hBd : ∀ t y s, 0 < s → 0 < deriv (fun s' => B t (halfLineMk s', y)) s := by
    intro t y s hs
    have hAd' := (differentiableAt_of_deriv_ne_zero (hAd y s hs).ne').hasDerivAt
    have hev : (fun s' => B t (halfLineMk s', y)) =ᶠ[𝓝 s]
        fun s' => (1 - SmoothReparam.step 0 1 t) * s' +
          SmoothReparam.step 0 1 t * A (halfLineMk s', y) := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [hB, halfLineCoord_mk_of_nonneg hs'.le]
    have hsum : HasDerivAt (fun s' => (1 - SmoothReparam.step 0 1 t) * s' +
          SmoothReparam.step 0 1 t * A (halfLineMk s', y))
        ((1 - SmoothReparam.step 0 1 t) * 1 +
          SmoothReparam.step 0 1 t * deriv (fun s' => A (halfLineMk s', y)) s) s :=
      ((hasDerivAt_id s).const_mul _).add (hAd'.const_mul _)
    rw [hev.deriv_eq, hsum.deriv]
    rcases (hσ t).1.eq_or_lt with hz | hz
    · rw [← hz]; simp
    · have := mul_pos hz (hAd y s hs)
      nlinarith [(hσ t).2]
  set E : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (halfLineMk (B t q), q.2) with hE
  have hEj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => E p.1 p.2) :=
    (contMDiff_halfLineMk_comp
      (((contMDiff_const.sub contMDiff_step_fst).mul (hcoord.comp contMDiff_snd)).add
        (contMDiff_step_fst.mul (hAsm.comp contMDiff_snd)))
      fun p => hBnn p.1 p.2).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hEfar : ∀ t (q : EuclideanHalfSpace 1 × N), RA ≤ halfLineCoord q.1 → E t q = q :=
    fun t q hq => by simp only [hE, hBfar t q hq, halfLineMk_coord]
  have hEsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (E t) := fun t =>
    (contMDiff_halfLineMk_comp (hBsm t) (hBnn t)).prodMk contMDiff_snd
  have hEd : ∀ t q, Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (E t) q) := by
    intro t q
    refine bijective_mfderiv_of_injective ?_
    have hqeq : ((halfLineMk (halfLineCoord q.1), q.2) : EuclideanHalfSpace 1 × N) = q :=
      Prod.ext (halfLineMk_coord q.1) rfl
    rw [← hqeq]
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with hz | hpos
    · rw [← hz]
      refine (injective_mfderiv_prodMk_halfLineMk_iff (hBsm t) (hBnn t) q.2).2 ?_
      have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2))
          (halfLineMk 0) :=
        ((hAsm _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      set Q : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2)) (halfLineMk 0) with hQ
      have hQd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => A (p, q.2))
          (halfLineMk 0) Q := h1.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B t (p, q.2))
          (halfLineMk 0) ((1 - SmoothReparam.step 0 1 t) •
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) +
          SmoothReparam.step 0 1 t • Q) :=
        ((hasMFDerivAt_halfLineCoord (halfLineMk 0)).const_smul (1 - SmoothReparam.step 0 1 t)).add
          (hQd.const_smul (SmoothReparam.step 0 1 t))
      rw [h2.mfderiv]
      show (1 - SmoothReparam.step 0 1 t) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 +
        SmoothReparam.step 0 1 t * Q (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ)
      refine ne_of_gt ?_
      rw [PiLp.single_apply, if_pos rfl, mul_one]
      rcases (hσ t).1.eq_or_lt with hs | hs
      · rw [← hs]; simp
      · have hQpos : (0 : ℝ) <
            SmoothReparam.step 0 1 t * Q (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
          mul_pos hs (hApos q.2)
        linarith [(hσ t).2]
    · exact (injective_mfderiv_iff_deriv_ne_zero (J := J) (Ψ := E t) hpos q.2
        ((hEsm t _).mdifferentiableAt (by simp)) (fun _ => rfl)).2 (by
        have hfun : (fun s' => halfLineCoord (E t (halfLineMk s', q.2)).1) =
            fun s' => B t (halfLineMk s', q.2) :=
          funext fun s' => halfLineCoord_mk_of_nonneg (hBnn _ _)
        rw [hfun]
        exact (hBd t q.2 _ hpos).ne')
  choose Ψ hΨ using fun t => exists_diffeomorph_eq_of_isClosedMap (hEsm t)
    (bijective_prodMk_halfLineMk (hBsm t).continuous (hBnn t) (hB0 t) (hBfar t) (hBd t))
    (isClosedMap_of_eq_self_of_le (hEsm t).continuous (hEfar t)) (hEd t)
  -- the level map at time `t`
  have hη : δ / 3 < δ / 2 := by linarith
  set τ : ℝ → ℝ := fun s => s * (1 - SmoothReparam.step (δ / 3) (δ / 2) s) with hτ
  have hτnn : ∀ s, 0 ≤ s → 0 ≤ τ s := fun s hs =>
    mul_nonneg hs (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hτnear : ∀ s, s ≤ δ / 3 → τ s = s := fun s hs => by
    simp only [hτ, SmoothReparam.step_of_le hη hs, sub_zero, mul_one]
  have hτfar : ∀ s, δ / 2 ≤ s → τ s = 0 := fun s hs => by
    simp only [hτ, SmoothReparam.step_of_ge hη hs, sub_self, mul_zero]
  have hτlt : ∀ s, 0 ≤ s → τ s < δ := by
    intro s hs
    rcases le_or_gt (δ / 2) s with h1 | h1
    · rw [hτfar s h1]
      exact hδ
    · have h2 : τ s ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (SmoothReparam.step_nonneg _ _ _)) hs
      linarith
  have hστ : ∀ t s, 0 ≤ s →
      0 ≤ SmoothReparam.step 0 1 t * τ s ∧ SmoothReparam.step 0 1 t * τ s < δ := fun t s hs =>
    ⟨mul_nonneg (hσ t).1 (hτnn s hs),
      (mul_le_of_le_one_left (hτnn s hs) (hσ t).2).trans_lt (hτlt s hs)⟩
  set κ : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord q.1)), q.2) with hκdef
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hκj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => κ p.1 p.2) :=
    (contMDiff_halfLineMk_comp
      (contMDiff_step_fst.mul ((hτsm.contMDiff.comp hcoord).comp contMDiff_snd))
      fun p => (hστ p.1 _ (halfLineCoord_nonneg _)).1).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hκU : ∀ t q, κ t q ∈ U := fun t q => hmemU _ (by
    simp only [hκdef]
    rw [halfLineCoord_mk_of_nonneg (hστ t _ (halfLineCoord_nonneg _)).1]
    exact (hστ t _ (halfLineCoord_nonneg _)).2)
  set P : ℝ → EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun t q => (q.1, (g (κ t q)).2) with hP
  have hPj : ContMDiff (𝓘(ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × (EuclideanHalfSpace 1 × N) => P p.1 p.2) := fun p =>
    (contMDiffAt_fst.comp p contMDiffAt_snd).prodMk (contMDiffAt_snd.comp p
      (ContMDiffAt.comp (g := g) p (hg _ (hκU _ _)).contMDiffAt (hκj p)))
  have hPsm : ∀ t, ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (P t) := fun t =>
    hPj.comp (contMDiff_const.prodMk contMDiff_id)
  have hsl : ∀ t (a : EuclideanHalfSpace 1),
      Bijective
          (fun x : N => (g (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord a)), x)).2) ∧
        ∀ x : N, Injective (mfderiv J J
          (fun x' : N =>
            (g (halfLineMk (SmoothReparam.step 0 1 t * τ (halfLineCoord a)), x')).2) x) :=
    fun t a => hslice _ (hστ t _ (halfLineCoord_nonneg _)).1 (hστ t _ (halfLineCoord_nonneg _)).2
  have hPfar : ∀ t (q : EuclideanHalfSpace 1 × N), δ / 2 ≤ halfLineCoord q.1 → P t q = q :=
    fun t q hq => by simp only [hP, hκdef, hτfar _ hq, mul_zero, hg0]
  choose Φ hΦ using fun t => exists_diffeomorph_eq_of_isClosedMap (hPsm t)
    (by
      constructor
      · intro q q' hqq'
        obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
        have h1' : q.1 = q'.1 := h1
        simp only [hκdef, ← h1'] at h2
        exact Prod.ext h1' ((hsl t q.1).1.1 h2)
      · rintro ⟨a, y⟩
        obtain ⟨x, hx⟩ := (hsl t a).1.2 y
        exact ⟨(a, x), Prod.ext rfl hx⟩)
    (isClosedMap_of_eq_self_of_le (hPsm t).continuous (hPfar t))
    (fun q => bijective_mfderiv_of_injective
      ((injective_mfderiv_iff_of_fst_eq ((hPsm t q).mdifferentiableAt (by simp))
        (fun _ => rfl)).2 ((hsl t q.1).2 q.2)))
  -- near the end
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (hgcont.isOpen_inter_preimage hU (isOpen_lt hcoord.continuous continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rwa [hzero]⟩)
  refine ⟨Φ, Ψ, min ε (δ / 3), max RA (δ / 2), lt_min hε (by linarith),
    ⟨hPj.congr fun p => congrFun (hΦ p.1) p.2, fun q => ?_, fun t x => ?_, fun t q hq => ?_⟩,
    ⟨hEj.congr fun p => congrFun (hΨ p.1) p.2, fun q => ?_, fun t x => ?_, fun t q hq => ?_⟩,
    fun p hp => ?_, fun t q => ⟨?_, ?_⟩⟩
  · rw [hΦ]
    simp only [hP, hκdef, SmoothReparam.step_of_le zero_lt_one le_rfl, zero_mul, hg0]
  · rw [hΦ]
    simp only [hP, hκdef, hzero, hτnear 0 (by linarith), mul_zero, hg0]
  · rw [hΦ]
    exact hPfar t q ((le_max_right _ _).trans hq)
  · rw [hΨ]
    simp only [hE, hB, SmoothReparam.step_of_le zero_lt_one le_rfl, sub_zero, one_mul, zero_mul,
      add_zero, halfLineMk_coord]
  · rw [hΨ]
    simp only [hE, hB0]
  · rw [hΨ]
    exact hEfar t q ((le_max_left _ _).trans hq)
  · obtain ⟨hpU, hgp⟩ := hO p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [hΨ, hΦ]
    simp only [hE, hB, hP, hκdef, SmoothReparam.step_of_ge zero_lt_one le_rfl, sub_self, zero_mul,
      zero_add, one_mul]
    rw [hAnear _ hgp, hhg p hpU, hτnear _ (lt_of_lt_of_le hp (min_le_right _ _)).le,
      halfLineMk_coord]
  · rw [hΦ]
    exact carriesAt_of_fst (g := g) (r := (κ t q).1) ((hPsm t q).mdifferentiableAt (by simp))
      (fun _ => rfl) (fun _ => rfl) ((hg _ (hκU t q)).mdifferentiableAt (by simp))
      (hgf _ (hκU t q))
  · rw [hΨ]
    exact carriesAt_of_snd ((hEsm t q).mdifferentiableAt (by simp)) (fun _ => rfl)
      (fun q => halfLineCoord_mk_of_nonneg (hBnn t q)) fun v hv =>
        mfderiv_level_eq_zero ((hAsm q).mdifferentiableAt (by simp))
          ((hBsm t q).mdifferentiableAt (by simp)) (l := fun r => (1 - SmoothReparam.step 0 1 t) *
            halfLineCoord q.1 + SmoothReparam.step 0 1 t * r) (by fun_prop) (fun _ => rfl)
              (hAf q v hv)

end Supplements.GraphHQFT
