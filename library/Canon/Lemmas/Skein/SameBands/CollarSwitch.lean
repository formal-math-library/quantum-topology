/-
The collar switch: the curves parallel to the core near the edge of a band, in two
parametrisations of the band.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Strands
import Canon.Lemmas.Skein.SameBands.CollarLevels
import Canon.Lemmas.Skein.SameBands.NormalizedLift

/-!
# The collar switch

A band of a family of annuli and Möbius bands (`Skein.IsTwistedBandFamily`) has level strands:
the curves at a fixed level of the strip, which run around the band until they close up.  This
file compares the level strands of two parametrisations `b i` and `b' i'` of one band.  Read in
the second parametrisation, the level strands of the first near the upper edge are graphs over
the direction of the band, and they lie near one edge; so two of them can be pushed, without
ever meeting, onto two level strands of the second parametrisation.

## Main results

* `Skein.IsTwistedBandFamily.turns_eq_of_band_eq`: level strands go around a band the same
  number of times in any two parametrisations.
* `Skein.IsTwistedBandFamily.isCoreSystem_graphStrand`: two curves of the strip of a band which
  advance along the band, close up after the turns of the level strands, and are separated by a
  level of the upper half of the strip, form a core system.
* `Skein.IsTwistedBandFamily.exists_isCoreFamily_collar`: **the collar switch**.  Two level
  strands of `b i` are joined to two level strands of `b' i'` by a family of core systems.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

namespace IsTwistedBandFamily

/-- Level strands go around a band the same number of times in any two parametrisations of the
band. -/
theorem turns_eq_of_band_eq (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b')
    {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') : turns b i = turns b' i' := by
  unfold turns
  by_cases hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)
  · rw [if_pos hper, if_pos ((hb.periodic_iff_of_band_eq hb' h).1 hper)]
  · rw [if_neg hper, if_neg fun h' => hper ((hb.periodic_iff_of_band_eq hb' h).2 h')]

/-- **Graph strands.**  Two curves `s ↦ (X k s, Y k s)` of the strip of the `i`-th band, of
period `2π` in the band, which advance along the band (`X k` increases, by as many turns as a
level strand makes before it closes up) in the upper half of the strip, the first below a level
`m` and the second above it, form a core system; so do their mirror images in the two
coordinates of the strip. -/
theorem isCoreSystem_graphStrand (hb : IsTwistedBandFamily I b) (i : Fin n)
    {X Y : Fin 2 → ℝ → ℝ} (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    (hX' : ∀ k s, 0 < deriv (X k) s)
    (hXper : ∀ k s, X k (s + 2 * Real.pi) = X k s + turns b i * (2 * Real.pi))
    (hYper : ∀ k s, Y k (s + 2 * Real.pi) = Y k s)
    (hY0 : ∀ k s, 0 < Y k s) (hY1 : ∀ k s, Y k s ≤ 1) {m : ℝ} (hm0 : ∀ s, Y 0 s < m)
    (hm1 : ∀ s, m < Y 1 s) {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1) (he : e = 1 ∨ e = -1) :
    Fibred.IsCoreSystem I fun k s =>
      b i (κ * X k (2 * Real.pi * s), e * Y k (2 * Real.pi * s)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  have hκκ : κ * κ = 1 := by rcases hκ with h | h <;> rw [h] <;> norm_num
  have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have habs : ∀ y : ℝ, |e * y| = |y| := fun y => by
    rcases he with h | h <;> rw [h] <;> simp
  have hstrip : ∀ k s, |e * Y k s| ≤ 1 := fun k s => by
    rw [habs, abs_of_pos (hY0 k s)]
    exact hY1 k s
  -- the curves advance: by whole turns over whole periods, and strictly in between
  have hmono : ∀ k, StrictMono (X k) := fun k => strictMono_of_deriv_pos (hX' k)
  have hXint : ∀ k (j : ℤ) (x : ℝ),
      X k (x + j * (2 * Real.pi)) = X k x + j * (turns b i * (2 * Real.pi)) := by
    intro k j x
    have hP : Function.Periodic (fun x => X k x - turns b i * x) (2 * Real.pi) := fun x => by
      show X k (x + 2 * Real.pi) - turns b i * (x + 2 * Real.pi) = X k x - turns b i * x
      rw [hXper]
      ring
    have h1 : X k (x + j * (2 * Real.pi)) - turns b i * (x + j * (2 * Real.pi)) =
        X k x - turns b i * x := (hP.int_mul j) x
    linarith
  refine hb.isCoreSystem_comp i
    (ζ := fun k s => (κ * X k (2 * Real.pi * s), e * Y k (2 * Real.pi * s)))
    (fun k => (contDiff_const.mul ((hX k).comp (contDiff_const.mul contDiff_id))).prodMk
      (contDiff_const.mul ((hY k).comp (contDiff_const.mul contDiff_id))))
    (fun k s => hstrip k _) (fun k s => ?_) (fun k s => ?_) (fun k k' s s' h => ?_)
  · -- the curves close up
    show b i (κ * X k (2 * Real.pi * (s + 1)), e * Y k (2 * Real.pi * (s + 1))) =
      b i (κ * X k (2 * Real.pi * s), e * Y k (2 * Real.pi * s))
    rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, hXper, hYper]
    rcases hκ with h | h
    · have h1 := hb.apply_add_turns_mul i 1 (κ * X k (2 * Real.pi * s))
        (e * Y k (2 * Real.pi * s))
      rw [← h1]
      congr 2
      rw [h]
      push_cast
      ring
    · have h1 := hb.apply_add_turns_mul i (-1) (κ * X k (2 * Real.pi * s))
        (e * Y k (2 * Real.pi * s))
      rw [← h1]
      congr 2
      rw [h]
      push_cast
      ring
  · -- the velocity does not vanish: the first coordinate advances
    have hdX : HasDerivAt (fun s : ℝ => κ * X k (2 * Real.pi * s))
        (κ * (deriv (X k) (2 * Real.pi * s) * (2 * Real.pi))) s := by
      have h1 : HasDerivAt (X k) (deriv (X k) (2 * Real.pi * s)) (2 * Real.pi * s) :=
        ((hX k).differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      exact (h1.comp s h2).const_mul κ
    have hdY : HasDerivAt (fun s : ℝ => e * Y k (2 * Real.pi * s))
        (deriv (fun s : ℝ => e * Y k (2 * Real.pi * s)) s) s :=
      ((contDiff_const.mul ((hY k).comp (contDiff_const.mul contDiff_id))).differentiable
        (by simp) s).hasDerivAt
    rw [(hdX.prodMk hdY).deriv]
    intro h
    have h2 : κ * (deriv (X k) (2 * Real.pi * s) * (2 * Real.pi)) = 0 := congrArg Prod.fst h
    have hκ0 : κ ≠ 0 := fun h0 => by rw [h0] at hκκ; norm_num at hκκ
    have h3 := hX' k (2 * Real.pi * s)
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact hκ0 h4
    · nlinarith
  · -- the curves are embedded and disjoint in the band
    obtain ⟨-, j, hj, hu⟩ := hb.eq_and_exists_int_of_apply_eq (hstrip k _) (hstrip k' _) h
    -- the levels: going around does not change the side of the core
    have hu' : Y k' (2 * Real.pi * s') = windSign b i j * Y k (2 * Real.pi * s) := by
      have h1 : e * (e * Y k' (2 * Real.pi * s')) =
          e * (windSign b i j * (e * Y k (2 * Real.pi * s))) := by rw [hu]
      have h2 : e * (e * Y k' (2 * Real.pi * s')) = Y k' (2 * Real.pi * s') := by
        rw [← mul_assoc, hee, one_mul]
      have h3 : e * (windSign b i j * (e * Y k (2 * Real.pi * s))) =
          windSign b i j * Y k (2 * Real.pi * s) := by
        rw [mul_left_comm, ← mul_assoc e e, hee, one_mul]
      rw [← h2, h1, h3]
    have hw : windSign b i j = 1 := by
      rcases windSign_eq_one_or b i j with h1 | h1
      · exact h1
      · rw [h1] at hu'
        linarith [hY0 k (2 * Real.pi * s), hY0 k' (2 * Real.pi * s')]
    rw [hw, one_mul] at hu'
    have hkk : k = k' := by
      by_contra hkk
      have : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by
        fin_cases k <;> fin_cases k' <;> simp_all
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [hm0 (2 * Real.pi * s), hm1 (2 * Real.pi * s')]
      · linarith [hm0 (2 * Real.pi * s'), hm1 (2 * Real.pi * s)]
    subst hkk
    refine ⟨rfl, ?_⟩
    -- the parameters: the first coordinate differs by whole turns
    obtain ⟨j', rfl⟩ := exists_eq_turns_mul_of_windSign b i hw
    push_cast at hj
    have hj' : X k (2 * Real.pi * s') =
        X k (2 * Real.pi * s) + κ * j' * (turns b i * (2 * Real.pi)) := by
      have h1 : κ * (κ * X k (2 * Real.pi * s')) =
          κ * (κ * X k (2 * Real.pi * s) + turns b i * j' * (2 * Real.pi)) := by rw [hj]
      have h2 : κ * (κ * X k (2 * Real.pi * s')) = X k (2 * Real.pi * s') := by
        rw [← mul_assoc, hκκ, one_mul]
      have h3 : κ * (κ * X k (2 * Real.pi * s) + turns b i * j' * (2 * Real.pi)) =
          X k (2 * Real.pi * s) + κ * j' * (turns b i * (2 * Real.pi)) := by
        rw [mul_add, ← mul_assoc, hκκ, one_mul]
        ring
      rw [← h2, h1, h3]
    obtain ⟨jj, hjj⟩ : ∃ jj : ℤ, (jj : ℝ) = κ * j' := by
      rcases hκ with h1 | h1
      · exact ⟨j', by rw [h1, one_mul]⟩
      · exact ⟨-j', by rw [h1]; push_cast; ring⟩
    refine ⟨jj, ?_⟩
    rw [← hjj, ← hXint k jj (2 * Real.pi * s)] at hj'
    have h5 := (hmono k).injective hj'
    have h6 : 2 * Real.pi * (s' - s - jj) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · linarith

/-- **The collar switch.**  If the `i`-th band of `b` and the `i'`-th band of `b'` are the same
set, two level strands of the first parametrisation are joined to two level strands of the
second by a family of core systems: the two curves stay embedded and disjoint all the way.  The
level strands of `b' i'` are run through forwards or backwards. -/
theorem exists_isCoreFamily_collar (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    ∃ (l l' : Fin 2 → ℝ) (ε : Bool) (C : ℝ → Fin 2 → ℝ → M),
      (∀ k, l k ≠ 0 ∧ |l k| ≤ 1) ∧ |l 0| ≠ |l 1| ∧ (∀ k, l' k ≠ 0 ∧ |l' k| ≤ 1) ∧
      |l' 0| ≠ |l' 1| ∧ Diagram.MarkedDiagram.IsCoreFamily2π I C ∧
      (∀ k s, C 0 k s = b i (turns b i * s, l k)) ∧
      ∀ k s, C 1 k s = b' i' (turns b' i' * Diagram.PlaneDiagram.flipParam ε s, l' k) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨κ, e, ψ, hκ, he, hψ, hlift, heq⟩ := hb.exists_isStripImmersion hb' h
  have hturns : turns b i = turns b' i' := hb.turns_eq_of_band_eq hb' h
  set μ : ℝ := (turns b i : ℝ) with hμ
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact_mod_cast turns_pos b i
  have hT : 0 < μ * (2 * Real.pi) := by positivity
  -- the change of parameters commutes with the translation by the turns of a level strand
  have hperT : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + μ * (2 * Real.pi), p.2) = ((ψ p).1 + μ * (2 * Real.pi), (ψ p).2) := by
    intro p hp
    by_cases hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)
    · have hw : windSign b i 1 = 1 := by
        unfold windSign
        rw [if_pos hper]
      have ht : turns b i = 1 := by
        unfold turns
        rw [if_pos hper]
      have h1 := heq p hp
      rw [hw, one_mul, one_mul] at h1
      rw [hμ, ht]
      simpa using h1
    · have hw : windSign b i 1 = -1 := by
        unfold windSign
        rw [if_neg hper]
        norm_num
      have ht : turns b i = 2 := by
        unfold turns
        rw [if_neg hper]
      have h1 := heq p hp
      have h2 := heq (p.1 + 2 * Real.pi, windSign b i 1 * p.2)
        (by rw [abs_windSign_mul]; exact hp)
      rw [h1, hw] at h2
      rw [hμ, ht]
      have e1 : (p.1 + ((2 : ℕ) : ℝ) * (2 * Real.pi), p.2) =
          ((p.1 + 2 * Real.pi + 2 * Real.pi, -1 * (-1 * p.2)) : ℝ × ℝ) := by
        ext <;> push_cast <;> ring
      rw [e1, h2]
      ext <;> push_cast <;> ring
  -- two levels near the upper edge
  obtain ⟨l₀, l₁, m, hl₀, hl₀₁, hl₁, hm0, hm1, hd₀, hd₁, hpos₀, hlt₀, hgt₁⟩ :=
    hψ.exists_levels hT hperT
  set L : Fin 2 → ℝ := ![l₀, l₁] with hL
  set L' : Fin 2 → ℝ := ![m / 2, (m + 1) / 2] with hL'
  have hL01 : ∀ k, 0 < L k ∧ L k < 1 := by
    intro k
    fin_cases k
    · exact ⟨hl₀, hl₀₁.trans hl₁⟩
    · exact ⟨hl₀.trans hl₀₁, hl₁⟩
  have hL'01 : ∀ k, 0 < L' k ∧ L' k < 1 := by
    intro k
    fin_cases k
    · exact ⟨by show 0 < m / 2; linarith, by show m / 2 < 1; linarith⟩
    · exact ⟨by show 0 < (m + 1) / 2; linarith, by show (m + 1) / 2 < 1; linarith⟩
  have habsL : ∀ k, |L k| < 1 := fun k => abs_lt.2 ⟨by linarith [(hL01 k).1], (hL01 k).2⟩
  -- the level curves, read in the second parametrisation
  have hγ : ∀ k, ContDiff ℝ ∞ fun x : ℝ => ψ (x, L k) := fun k =>
    contDiff_iff_contDiffAt.2 fun x =>
      (hψ.contDiffAt (p := (x, L k)) (habsL k)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hγd : ∀ k x, HasDerivAt (fun x : ℝ => (ψ (x, L k)).1)
      ((fderiv ℝ ψ (x, L k) (1, 0)).1) x := by
    intro k x
    have hF : HasFDerivAt ψ (fderiv ℝ ψ (x, L k)) (x, L k) :=
      ((hψ.contDiffAt (p := (x, L k)) (habsL k)).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun r : ℝ => ((r, L k) : ℝ × ℝ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (L k))
    exact hasFDerivAt_fst.comp_hasDerivAt x (hF.comp_hasDerivAt x hpath)
  have hγpos : ∀ k x, 0 < (fderiv ℝ ψ (x, L k) (1, 0)).1 := by
    intro k x
    fin_cases k
    · exact hd₀ x
    · exact hd₁ x
  have hγ2 : ∀ k x, 0 < (ψ (x, L k)).2 ∧ (ψ (x, L k)).2 ≤ 1 := by
    intro k x
    refine ⟨?_, (abs_le.1 (hψ.abs_snd_le (p := (x, L k)) (habsL k).le)).2⟩
    fin_cases k
    · exact hpos₀ x
    · exact hm0.trans (hgt₁ x)
  -- the straight-line homotopy of the two curves to two levels of the second parametrisation
  set X : ℝ → Fin 2 → ℝ → ℝ := fun u k s => (1 - u) * (ψ (μ * s, L k)).1 + u * (μ * s) with hX
  set Y : ℝ → Fin 2 → ℝ → ℝ := fun u k s => (1 - u) * (ψ (μ * s, L k)).2 + u * L' k with hY
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, ∀ s : ℝ, κ * s = Diagram.PlaneDiagram.flipParam ε s := by
    rcases hκ with h1 | h1
    · exact ⟨false, fun s => by rw [h1]; simp [Diagram.PlaneDiagram.flipParam]⟩
    · exact ⟨true, fun s => by rw [h1]; simp [Diagram.PlaneDiagram.flipParam]⟩
  have hψs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ (μ * (2 * Real.pi * q.2), L k) := fun k =>
    (hγ k).comp (contDiff_const.mul (contDiff_const.mul contDiff_snd))
  refine ⟨L, fun k => e * L' k, ε, fun u k s => b' i' (κ * X u k s, e * Y u k s),
    fun k => ⟨(hL01 k).1.ne', (habsL k).le⟩, ?_, fun k => ⟨?_, ?_⟩, ?_,
    ⟨fun k => ?_, fun u hu => ?_⟩, fun k s => ?_, fun k s => ?_⟩
  · show |l₀| ≠ |l₁|
    rw [abs_of_pos hl₀, abs_of_pos (hl₀.trans hl₀₁)]
    exact hl₀₁.ne
  · have he0 : e ≠ 0 := by rcases he with h1 | h1 <;> rw [h1] <;> norm_num
    exact mul_ne_zero he0 (hL'01 k).1.ne'
  · have : |e * L' k| = |L' k| := by rcases he with h1 | h1 <;> rw [h1] <;> simp
    rw [this, abs_of_pos (hL'01 k).1]
    exact (hL'01 k).2.le
  · have h1 : ∀ y : ℝ, |e * y| = |y| := fun y => by
      rcases he with h1 | h1 <;> rw [h1] <;> simp
    show |e * (m / 2)| ≠ |e * ((m + 1) / 2)|
    rw [h1, h1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    intro h2
    linarith
  · -- smoothness in the two variables
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (κ * ((1 - q.1) * (ψ (μ * (2 * Real.pi * q.2), L k)).1 + q.1 * (μ * (2 * Real.pi * q.2))),
          e * ((1 - q.1) * (ψ (μ * (2 * Real.pi * q.2), L k)).2 + q.1 * L' k)) :=
      (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul (hψs k).fst).add
        (contDiff_fst.mul (contDiff_const.mul (contDiff_const.mul contDiff_snd))))).prodMk
        (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul (hψs k).snd).add
          (contDiff_fst.mul contDiff_const)))
    exact (hb'.1 i').comp h1.contMDiff
  · -- at each time the two curves are graph strands
    have hXc : ∀ k, ContDiff ℝ ∞ (X u k) := fun k =>
      (contDiff_const.mul ((hγ k).comp (contDiff_const.mul contDiff_id)).fst).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id))
    have hYc : ∀ k, ContDiff ℝ ∞ (Y u k) := fun k =>
      (contDiff_const.mul ((hγ k).comp (contDiff_const.mul contDiff_id)).snd).add
        contDiff_const
    refine hb'.isCoreSystem_graphStrand i' hXc hYc (fun k s => ?_) (fun k s => ?_)
      (fun k s => ?_) (fun k s => ?_) (fun k s => ?_) (m := m) (fun s => ?_) (fun s => ?_) hκ he
    · -- the first coordinate advances
      have h1 : HasDerivAt (fun s : ℝ => (ψ (μ * s, L k)).1)
          ((fderiv ℝ ψ (μ * s, L k) (1, 0)).1 * μ) s := by
        have h2 : HasDerivAt (fun s : ℝ => μ * s) μ s := by
          simpa using (hasDerivAt_id s).const_mul μ
        exact (hγd k (μ * s)).comp s h2
      have h3 : HasDerivAt (X u k)
          ((1 - u) * ((fderiv ℝ ψ (μ * s, L k) (1, 0)).1 * μ) + u * (μ * 1)) s :=
        (h1.const_mul (1 - u)).add (((hasDerivAt_id s).const_mul μ).const_mul u)
      rw [h3.deriv]
      have h4 := mul_pos (hγpos k (μ * s)) hμ0
      rcases le_or_gt u (1 / 2) with h5 | h5
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    · show (1 - u) * (ψ (μ * (s + 2 * Real.pi), L k)).1 + u * (μ * (s + 2 * Real.pi)) =
        (1 - u) * (ψ (μ * s, L k)).1 + u * (μ * s) + turns b' i' * (2 * Real.pi)
      rw [show μ * (s + 2 * Real.pi) = μ * s + μ * (2 * Real.pi) by ring,
        hperT (μ * s, L k) (habsL k).le, ← hturns, ← hμ]
      ring
    · show (1 - u) * (ψ (μ * (s + 2 * Real.pi), L k)).2 + u * L' k =
        (1 - u) * (ψ (μ * s, L k)).2 + u * L' k
      rw [show μ * (s + 2 * Real.pi) = μ * s + μ * (2 * Real.pi) by ring,
        hperT (μ * s, L k) (habsL k).le]
    · show 0 < (1 - u) * (ψ (μ * s, L k)).2 + u * L' k
      have h1 := (hγ2 k (μ * s)).1
      have h2 := (hL'01 k).1
      rcases le_or_gt u (1 / 2) with h5 | h5
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    · show (1 - u) * (ψ (μ * s, L k)).2 + u * L' k ≤ 1
      have h1 := (hγ2 k (μ * s)).2
      have h2 := (hL'01 k).2
      nlinarith [hu.1, hu.2]
    · show (1 - u) * (ψ (μ * s, l₀)).2 + u * (m / 2) < m
      have h1 := hlt₀ (μ * s)
      rcases le_or_gt u (1 / 2) with h5 | h5
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    · show m < (1 - u) * (ψ (μ * s, l₁)).2 + u * ((m + 1) / 2)
      have h1 := hgt₁ (μ * s)
      rcases le_or_gt u (1 / 2) with h5 | h5
      · nlinarith [hu.1]
      · nlinarith [hu.2]
  · -- the beginning: the level strands of the first parametrisation
    show b' i' (κ * ((1 - 0) * (ψ (μ * s, L k)).1 + 0 * (μ * s)),
      e * ((1 - 0) * (ψ (μ * s, L k)).2 + 0 * L' k)) = b i (μ * s, L k)
    rw [sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero]
    exact hlift (μ * s, L k) (habsL k).le
  · -- the end: level strands of the second parametrisation
    show b' i' (κ * ((1 - 1) * (ψ (μ * s, L k)).1 + 1 * (μ * s)),
      e * ((1 - 1) * (ψ (μ * s, L k)).2 + 1 * L' k)) =
      b' i' (turns b' i' * Diagram.PlaneDiagram.flipParam ε s, e * L' k)
    rw [sub_self, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul, ← hε,
      ← hturns, ← hμ]
    congr 2
    ring

end IsTwistedBandFamily

end Skein
