/-
A framed knot moved through a threaded link: from the data of an isotopy to a move of a band.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.Transparency.HitSet
import Canon.Lemmas.Skein.Transparency.HitEvent
import Canon.Lemmas.Skein.Transparency.ThinClause
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.Basic

/-!
# A knot moved through a link

Let `b` be bands, `c` further bands and `F t`, `1 ≤ t ≤ 2`, a moving band which avoids the cores
of `c` and whose core is transverse to the cores of `b`.  The hits in one period are finitely
many, and if every event at a band of `b` multiplies the threading by a square root `σ` of `1`,
then threading along `b`, `c`, `F 1` is `σ` to the parity of the number of hits times threading
along `b`, `c`, `F 2`.

The time runs as `1 + (1 - cos (π u)) / 2`, so that the move is defined for all real times.

## Main results

* `Skein.Transparency.threadFamily_append_snoc_eq_pow_smul`
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Transparency

/-- A time change which maps every real number into `[1, 2]`, with `0 ↦ 1` and `1 ↦ 2`. -/
def windowTime (u : ℝ) : ℝ :=
  1 + (1 - Real.cos (Real.pi * u)) / 2

/-- The time change is smooth. -/
theorem contDiff_windowTime : ContDiff ℝ ∞ windowTime := by
  unfold windowTime
  fun_prop

/-- The time change takes its values in `[1, 2]`. -/
theorem windowTime_mem (u : ℝ) : windowTime u ∈ Icc (1 : ℝ) 2 := by
  unfold windowTime
  constructor <;> linarith [Real.cos_le_one (Real.pi * u), Real.neg_one_le_cos (Real.pi * u)]

/-- The time change starts at `1`. -/
theorem windowTime_zero : windowTime 0 = 1 := by simp [windowTime]

/-- The time change ends at `2`. -/
theorem windowTime_one : windowTime 1 = 2 := by
  simp [windowTime]
  norm_num

/-- The derivative of the time change. -/
theorem hasDerivAt_windowTime (u : ℝ) :
    HasDerivAt windowTime (Real.pi * Real.sin (Real.pi * u) / 2) u := by
  have h := ((((hasDerivAt_id u).const_mul Real.pi).cos.const_sub 1).div_const 2).const_add 1
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- The time change is a bijection of `[0, 1]` onto `[1, 2]`. -/
theorem windowTime_bijOn : BijOn windowTime (Icc 0 1) (Icc 1 2) := by
  have hmono : StrictMonoOn windowTime (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiff_windowTime.continuous.continuousOn
      fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_windowTime u).deriv]
    have : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])
    positivity
  refine ⟨fun u _ => windowTime_mem u, hmono.injOn, fun t ht => ?_⟩
  have := intermediate_value_Icc zero_le_one contDiff_windowTime.continuous.continuousOn
  rw [windowTime_zero, windowTime_one] at this
  exact this ht

/-- A power of a square root of `1` depends only on the exponent modulo `2`. -/
theorem pow_val_natCast_eq_pow {R : Type*} [Monoid R] {σ : R} (hσ : σ * σ = 1) (n : ℕ) :
    σ ^ (n : ZMod 2).val = σ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, pow_two, hσ, one_pow, mul_one]

/-- Replacing the last band of the second family of an appended family. -/
theorem update_append_snoc {α : Type*} {l m : ℕ} (b : Fin l → α) (c : Fin m → α) (x y : α) :
    update (Fin.append b (Fin.snoc c x)) (Fin.natAdd l (Fin.last m)) y =
      Fin.append b (Fin.snoc c y) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    have h : Fin.castAdd (m + 1) j ≠ Fin.natAdd l (Fin.last m) := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    rw [update_of_ne h, Fin.append_left, Fin.append_left]
  | right j =>
    induction j using Fin.lastCases with
    | last => rw [update_self, Fin.append_right, Fin.snoc_last]
    | cast k =>
      have h : Fin.natAdd l k.castSucc ≠ Fin.natAdd l (Fin.last m) := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      rw [update_of_ne h]
      simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] {l m : ℕ}

/-- **A framed knot moved through a link.**  The bands `b` and the bands `c` with the moving band
are band families at the two ends, the core of the moving band avoids those of `c` and is
transverse to those of `b`.  Then the hits are finitely many, and if events at bands of `b`
multiply the threading along the germs by a square root `σ` of `1`, the threadings at the two
ends differ by `σ` to the parity of the number of hits. -/
theorem threadFamily_append_snoc_eq_pow_smul (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (A : Rˣ) (P : Fin (l + (m + 1)) → R[X]) {σ : R} (hσ : σ * σ = 1)
    (hev : ∀ B i₁ s₁ s₂ δ, IsEvent I B i₁ (Fin.natAdd l (Fin.last m)) s₁ s₂ δ →
      (∃ j : Fin l, i₁ = Fin.castAdd (m + 1) j) →
      ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Ioc 0 d, germThread o A P (B v) = σ • germThread o A P (B (-v)))
    {b : Fin l → ℝ × ℝ → M} {c : Fin m → ℝ × ℝ → M} {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hFband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F t)
    (h₁ : IsBandFamily I (Fin.append b (Fin.snoc c (F 1))))
    (h₂ : IsBandFamily I (Fin.append b (Fin.snoc c (F 2))))
    (havoid : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ i y, F t (x, 0) ≠ c i (y, 0))
    (htr : ∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ => F q.2 (q.1, 0)) (fun y : ℝ => b i (y, 0)) (univ ×ˢ Icc 1 2)) :
    {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
        ∃ i y, F p.2 (p.1, 0) = b i (y, 0)}.Finite ∧
      threadFamily o A P (Fin.append b (Fin.snoc c (F 1))) =
        σ ^ (({p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
            ∃ i y, F p.2 (p.1, 0) = b i (y, 0)}.ncard : ℕ) : ZMod 2).val •
          threadFamily o A P (Fin.append b (Fin.snoc c (F 2))) := by
  classical
  set G : ℝ × ℝ → M := fun q => F q.2 (q.1, 0) with hGdef
  set Hs := {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
    ∃ i y, F p.2 (p.1, 0) = b i (y, 0)} with hHs
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G := by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, ((q.1, 0) : ℝ × ℝ)) := by fun_prop
    exact hF.comp (contMDiff_iff_contDiff.2 h)
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun y : ℝ => b i (y, 0) := fun i => by
    have h := h₁.1 (Fin.castAdd (m + 1) i)
    rw [Fin.append_left] at h
    exact h.comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  have hcper : ∀ i, Periodic (fun y : ℝ => b i (y, 0)) 1 := fun i y => by
    simpa [Fin.append_left] using h₁.2.1 (Fin.castAdd (m + 1) i) y 0
  have hfin : Hs.Finite := by
    refine ((finite_univ (α := Fin l)).biUnion fun i _ => finite_hits hE hG (hcore i) (hcper i)
      (a := 1) (b := 2) fun θ u hu s hs => (htr i (θ, u) ⟨mem_univ θ, hu⟩ s hs).2.2).subset ?_
    rintro p ⟨hx, ht, i, y, hy⟩
    exact mem_iUnion₂.2 ⟨i, mem_univ i, ⟨hx, ht⟩, y, hy.symm⟩
  refine ⟨hfin, ?_⟩
  -- the move on `[0, 1]`
  set i₀ := Fin.natAdd l (Fin.last m)
  set B := Fin.append b (Fin.snoc c (F 1)) with hB
  set F' : ℝ → ℝ × ℝ → M := fun u => F (windowTime u) with hF'
  have hup : ∀ u, update B i₀ (F' u) = Fin.append b (Fin.snoc c (F (windowTime u))) :=
    fun u => update_append_snoc b c _ _
  have hb0 : IsBandFamily I (update B i₀ (F' 0)) := by rw [hup, windowTime_zero]; exact h₁
  have hb1 : IsBandFamily I (update B i₀ (F' 1)) := by rw [hup, windowTime_one]; exact h₂
  -- a hit is a hit of a band of `b`
  have hwhich : ∀ u s i r, i ≠ i₀ → coreMap F' (u, s) = B i (r, 0) →
      ∃ j, i = Fin.castAdd (m + 1) j ∧ F (windowTime u) (s, 0) = b j (r, 0) := by
    intro u s i r hi he
    induction i using Fin.addCases with
    | left j =>
      refine ⟨j, rfl, ?_⟩
      rw [hB, Fin.append_left] at he
      exact he
    | right j =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast k =>
        rw [hB, Fin.append_right, Fin.snoc_castSucc] at he
        exact absurd he (havoid s _ (windowTime_mem u) k r)
  have hne : ∀ j : Fin l, Fin.castAdd (m + 1) j ≠ i₀ := fun j h => by
    have := congrArg Fin.val h
    simp [i₀] at this
    omega
  set S : Finset (ℝ × ℝ) :=
    hfin.toFinset.image fun p => (invFunOn windowTime (Icc 0 1) p.2, p.1) with hS
  have hinv : ∀ t ∈ Icc (1 : ℝ) 2, invFunOn windowTime (Icc 0 1) t ∈ Icc (0 : ℝ) 1 ∧
      windowTime (invFunOn windowTime (Icc 0 1) t) = t := fun t ht =>
    invFunOn_pos (windowTime_bijOn.surjOn ht)
  have hmove : IsBandMove I B i₀ F' (fun i => ∃ j : Fin l, i = Fin.castAdd (m + 1) j) S := by
    refine ⟨?_, fun u s t => (hFband _ (windowTime_mem u)).2.1 0 s t,
      fun u _ => (hFband _ (windowTime_mem u)).isBandGerm, hb0.isBandGerm, hb1.isBandGerm,
      fun p => ?_, fun u _ s i r hi he => ?_, fun u hu s hs i r hi he => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (windowTime p.1, p.2) :=
        (contDiff_windowTime.comp contDiff_fst).prodMk contDiff_snd
      exact hF.comp (contMDiff_iff_contDiff.2 h1)
    · rw [hS, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hx, ht, i, y, hy⟩ := hfin.mem_toFinset.1 hq
        refine ⟨(hinv _ ht).1, hx, Fin.castAdd (m + 1) i, hne i, y, ?_⟩
        simp only [coreMap, hF', (hinv _ ht).2, hB, Fin.append_left]
        exact hy
      · rintro ⟨hu, hs, i, hi, r, he⟩
        obtain ⟨j, -, hj⟩ := hwhich p.1 p.2 i r hi he
        refine ⟨(p.2, windowTime p.1),
          hfin.mem_toFinset.2 ⟨hs, windowTime_mem _, j, r, hj⟩, Prod.ext ?_ rfl⟩
        exact windowTime_bijOn.injOn.leftInvOn_invFunOn hu
    · obtain ⟨j, hij, -⟩ := hwhich u s i r hi he
      exact ⟨j, hij⟩
    · obtain ⟨j, rfl, hj⟩ := hwhich u s i r hi he
      have hu0 : u ≠ 0 := by
        rintro rfl
        have := (hb0.isBandGerm.2.2.2.1 i₀ (Fin.castAdd (m + 1) j) s r (by
          rw [update_self, update_of_ne (hne j)]
          exact he)).1
        exact hne j this.symm
      have hu1 : u ≠ 1 := by
        rintro rfl
        have := (hb1.isBandGerm.2.2.2.1 i₀ (Fin.castAdd (m + 1) j) s r (by
          rw [update_self, update_of_ne (hne j)]
          exact he)).1
        exact hne j this.symm
      have hpos : Real.pi * Real.sin (Real.pi * u) / 2 ≠ 0 := by
        have : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (hu.1.lt_of_ne' hu0))
          (by nlinarith [Real.pi_pos, hu.2.lt_of_ne hu1])
        positivity
      set k := Real.pi * Real.sin (Real.pi * u) / 2
      -- the reparametrisation `(u, s) ↦ (s, windowTime u)`
      have hΨ : HasFDerivAt (fun q : ℝ × ℝ => (q.2, windowTime q.1))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (k • ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, s) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, s))).prodMk
          (HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) (u, s) (hasDerivAt_windowTime u)
            hasFDerivAt_fst)
      have h3 := exists_add_eq_of_sup_range_eq_top
        (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I G (s, windowTime u))
        (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => b j (y, 0)) r)
        (htr j (s, windowTime u) ⟨mem_univ s, windowTime_mem u⟩ r hj).2.2
      intro v
      obtain ⟨a, d, had⟩ := h3 v
      refine ⟨(a.2 / k, a.1), d, ?_⟩
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I G
          ((fun q : ℝ × ℝ => (q.2, windowTime q.1)) (u, s)) := hG.mdifferentiableAt (by simp)
      have e := mfderiv_comp (u, s) hd hΨ.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hΨ.fderiv] at e
      have key : ∀ g : ℝ → M, g = (fun y : ℝ => b j (y, 0)) →
          (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (G ∘ fun q : ℝ × ℝ => (q.2, windowTime q.1)) (u, s)
              (a.2 / k, a.1)) +
            (show E from mfderiv 𝓘(ℝ, ℝ) I g r d) = v := by
        rintro g rfl
        rw [e]
        have hL : ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (k • ContinuousLinearMap.fst ℝ ℝ ℝ))
            (a.2 / k, a.1) = a := by
          simp [mul_div_cancel₀ _ hpos]
        refine Eq.trans ?_ had
        exact congrArg (fun x : E => x + (show E from mfderiv 𝓘(ℝ, ℝ) I
          (fun y : ℝ => b j (y, 0)) r d))
          (congrArg (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I G (s, windowTime u)) hL)
      exact key _ (funext fun y => by rw [hB, Fin.append_left])
  have hmain := hmove.threadFamily_eq_pow_smul_of_isEvent hσ hev hb0 hb1
  have hcard : S.card = Hs.ncard := by
    rw [ncard_eq_toFinset_card Hs hfin, hS]
    refine Finset.card_image_of_injOn fun p hp q hq e => ?_
    simp only [Prod.mk.injEq] at e
    refine Prod.ext e.2 ?_
    rw [← (hinv _ (hfin.mem_toFinset.1 hp).2.1).2, ← (hinv _ (hfin.mem_toFinset.1 hq).2.1).2, e.1]
  rw [hup, hup, windowTime_zero, windowTime_one, hcard] at hmain
  rw [pow_val_natCast_eq_pow hσ]
  exact hmain

end Skein.Transparency
