/-
An unknotted component of a link straightened.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherTangle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.BesideCurve
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Inversion
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.LineWord
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.OvalBranches

/-!
# A diagram with a straightened component

A link whose first component is unknotted has a diagram in which this component has one minimum
and one maximum, a branch at the far left and a branch that only moves sideways: the component
becomes a large oval and the others are moved into general position in the middle of it.

## Main results

* `SkeinStructure.LoopExpansion.exists_isLineCurve`.
* `SkeinStructure.LoopExpansion.exists_isLineWord_of_isotopicB_unknot`.
-/

open Set Autonomous.WordCat TangleB TangleB.RibbonCat Kontsevich Kontsevich.Plat
  Kontsevich.CutWalk
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion.IsLineCurve

variable {k : ℕ} {S : TangleB 0 (k + 1)} {τb τt : ℝ}

/-- Above the minimum the first component has the leftmost point. -/
theorem isPointAt_zero (hS : IsLineCurve S τb τt)
    (hrange : ∀ c σ, c ≠ 0 →
      (S.circle c σ).2.2 ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt))
    (hb : (deriv (S.circle 0) τb).2.2 = 0) (ht : (deriv (S.circle 0) τt).2.2 = 0)
    {z : ℝ} {s : Bool} {l : List Bool} (hl : S.IsLevelWord 0 S.width z (s :: l)) :
    IsPointAt S z 0 0 := by
  have hz : z ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt) := by
    obtain ⟨js, hjs, -, -, hsigns⟩ := hl.2
    cases js with
    | nil => simp [jetSigns] at hsigns
    | cons j js =>
      obtain ⟨hj, hjz, -, -⟩ := (hjs j).1 List.mem_cons_self
      obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
      change (S.circle c σ).2.2 = z at hjz
      subst hjz
      by_cases hc : c = 0
      · subst hc
        obtain ⟨h1, h2⟩ := hS.height_mem_Icc σ
        refine ⟨h1.lt_of_ne fun e => vert_ne_zero_of_isLevelWord (by rw [e]; exact hl) hb,
          h2.lt_of_ne fun e => vert_ne_zero_of_isLevelWord (by rw [← e]; exact hl) ht⟩
      · exact hrange c σ hc
  obtain ⟨σ, hσ, hσz⟩ := hS.exists_rising hz
  refine ⟨S.circle 0 σ, mem_range_self σ, hσz, ?_⟩
  suffices h : {q ∈ S.carrier | q.2.2 = z ∧ q.1 < (S.circle 0 σ).1} = ∅ by rw [h, ncard_empty]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro q ⟨hq, hqz, hlt⟩
  obtain hq | hq := hq
  · obtain ⟨i, -⟩ := mem_iUnion.1 hq
    exact i.elim0
  · obtain ⟨c, r, rfl⟩ := mem_iUnion.1 hq
    exact (hS.leftmost σ hσ c r (hqz.trans hσz.symm) fun e =>
      (ne_of_lt hlt) (congrArg Prod.fst e)).not_gt hlt

end SkeinStructure.LoopExpansion.IsLineCurve

namespace SkeinStructure.LoopExpansion

variable {m : ℕ}

/-- The scaling of the second coordinate by `1 + c`. -/
private def depthMap (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ +
    c • (EuclideanSpace.proj (1 : Fin 3)).smulRight (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))

/-- The coordinates of the scaled point. -/
private theorem depthMap_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    depthMap c p = !₂[p 0, (1 + c) * p 1, p 2] := by
  ext j
  fin_cases j <;> simp [depthMap]
  ring

/-- The scaling by a positive factor is injective. -/
private theorem depthMap_injective {c : ℝ} (hc : 0 < 1 + c) :
    Function.Injective (depthMap c) := fun p q h => by
  rw [depthMap_apply, depthMap_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [hc.ne'] at h0 h1 h2
  ext j
  fin_cases j
  exacts [h0, h1, h2]

/-- Two compact sets that do not meet are a positive distance apart. -/
private theorem exists_sep {K₁ K₂ : Set (ℝ × ℝ × ℝ)} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hd : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, ∀ p q, dist p x < δ → dist q y < δ → p ≠ q := by
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings h₁ h₂.isClosed
  refine ⟨δ, hδ, fun x hx y hy p q hp hq e => Set.disjoint_left.1 h
    (Metric.mem_thickening_iff.2 ⟨x, hx, hp⟩) (e ▸ Metric.mem_thickening_iff.2 ⟨y, hy, hq⟩)⟩

/-- **A line curve.** A link whose first component is a large oval and whose further components
stay in the middle of it is isotopic to the link of a tangle with a word whose first component
rises once, to the left of everything, and falls once. -/
theorem exists_isLineCurve {L : Link3 (m + 1)} {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 < R)
    (hεR : R + 3 ≤ 1 / (4 * ε))
    (hU : ∀ t, L 0 t = ofBoxSpace (oval ε (t / (2 * Real.pi))))
    (hLR : ∀ (i : Fin m) t j, |L i.succ t j| ≤ R) :
    ∃ (S : TangleB 0 (m + 1)) (w : List (Slab RibbonCat.sig)) (τb τt : ℝ),
      S.IsMorseWord w ∧ IsLineCurve S τb τt ∧
      (∀ c σ, c ≠ 0 → (S.circle c σ).2.2 ∈ Ioo (circleHeight S 0 τb) (circleHeight S 0 τt)) ∧
      (deriv (S.circle 0) τb).2.2 = 0 ∧ (deriv (S.circle 0) τt).2.2 = 0 ∧
      L.IsotopicB (circleLink3 S) := by
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / (4 * ε) := ⟨_, rfl⟩
  rw [← hA] at hεR
  obtain ⟨K, hK⟩ : ∃ K, K = max (1 / ε ^ 2) R + 2 := ⟨_, rfl⟩
  have hK1 : 1 / ε ^ 2 + 2 ≤ K := hK ▸ by linarith [le_max_left (1 / ε ^ 2) R]
  have hK2 : R + 2 ≤ K := hK ▸ by linarith [le_max_right (1 / ε ^ 2) R]
  have hK0 : 0 < 2 * K := by linarith
  -- the link moved into a box
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = !₂[K, 0, K] := ⟨_, rfl⟩
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 + u * (1 / (R + 1) - 1) := fun u hu => by
    have h1 : 0 < 1 / (R + 1) := by positivity
    nlinarith [hu.1, hu.2, mul_nonneg hu.1 h1.le]
  have hinj1 := depthMap_injective (hc 1 ⟨zero_le_one, le_rfl⟩)
  set M : Link3 (m + 1) := L.mapAffine (depthMap (1 * (1 / (R + 1) - 1))) hinj1 v with hMdef
  have hM : ∀ i t, toBoxSpace (M i t) =
      (L i t 0 + K, L i t 1 / (R + 1), L i t 2 + K) := fun i t => by
    rw [hMdef, Knot.Link.mapAffine_apply, depthMap_apply, hv]
    simp [Prod.ext_iff]
    ring
  have hiso₁ : L.IsotopicB M := Knot.Link.isotopic_of_linearFamily L L M
    (fun u => depthMap (u * (1 / (R + 1) - 1))) (fun u => u • v)
    (by
      have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          p.2 + (p.1 * (1 / (R + 1) - 1)) •
            (EuclideanSpace.proj (1 : Fin 3) p.2 • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) :=
        contDiff_snd.add ((contDiff_fst.mul contDiff_const).smul
          (ContDiff.smul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd)
            contDiff_const))
      exact h)
    (contDiff_id.smul contDiff_const) (fun u hu => depthMap_injective (hc u hu))
    (fun i t => by ext j; fin_cases j <;> simp [depthMap_apply])
    (fun i t => by simp [hMdef])
  let γ : ℝ → ℝ × ℝ × ℝ := fun τ => oval ε τ + (K, 0, K)
  have hγ : ∀ t, toBoxSpace (M 0 t) = γ (t / (2 * Real.pi)) := fun t => by
    rw [hM, hU]
    simp [γ, oval]
  have hγd : deriv γ = deriv (oval ε) := funext fun τ => deriv_add_const _
  have hγsm : ContDiff ℝ ∞ γ := (contDiff_oval hε).add contDiff_const
  have hγper : Function.Periodic γ 1 := fun τ => by simp [γ, periodic_oval (ε := ε) τ]
  have hγinj : ∀ τ τ', γ τ = γ τ' → ∃ n : ℤ, τ - τ' = n := fun τ τ' h =>
    eq_of_oval_eq hε (by rw [add_right_cancel h]) (by rw [add_right_cancel h])
  have hcoord : ∀ (i : Fin m) t, |L i.succ t 0| ≤ R ∧ |L i.succ t 1| ≤ R ∧ |L i.succ t 2| ≤ R :=
    fun i t => ⟨hLR i t 0, hLR i t 1, hLR i t 2⟩
  obtain ⟨Mb, hMb⟩ : ∃ Mb : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) m,
      ∀ i t, Mb i t = toBoxSpace (M i.succ t) :=
    ⟨(M.map toBoxSpace toBoxSpace.contDiff.contMDiff toBoxSpace_injective fun x => by
      rw [mfderiv_eq_fderiv, toBoxSpace.fderiv]
      exact toBoxSpace_injective).sublink (Fin.succEmb m), fun i t => rfl⟩
  let C : TangleB 0 m := TangleB.ofLink (2 * K) (2 * K) hK0 hK0 Mb fun i t => by
    obtain ⟨h0, h1, h2⟩ := hcoord i t
    rw [hMb, hM]
    rw [abs_le] at h0 h1 h2
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, ?_, ?_, by dsimp only; linarith,
      by dsimp only; linarith⟩
    · show -1 < L i.succ t 1 / (R + 1)
      rw [lt_div_iff₀ (by linarith)]; linarith
    · show L i.succ t 1 / (R + 1) < 1
      rw [div_lt_iff₀ (by linarith)]; linarith
  have hC : ∀ c σ, C.circle c σ = toBoxSpace (M c.succ (2 * Real.pi * σ)) := fun c σ => hMb c _
  -- room for small motions
  obtain ⟨δ₀, hδ₀, hsep⟩ := exists_sep
    (hγper.compact_of_continuous one_ne_zero hγsm.continuous)
    (isCompact_iUnion fun c => (C.circle_periodic c).compact_of_continuous one_ne_zero
      (C.circle_contDiff c).continuous)
    (disjoint_left.2 fun p hp hp' => by
      obtain ⟨τ, rfl⟩ := hp
      obtain ⟨c, σ, hσ⟩ := mem_iUnion.1 hp'
      rw [hC, show γ τ = γ (2 * Real.pi * τ / (2 * Real.pi)) by
        rw [mul_div_cancel_left₀ _ (by positivity)], ← hγ] at hσ
      exact Fin.succ_ne_zero c (M.injective (toBoxSpace_injective hσ)).1)
  obtain ⟨δ, hδ, hδ₀', hδ4⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 / 4 :=
    ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨G, hG, hG0, hGnear, wC, hwC⟩ := exists_family_isMorseWord_near C hδ
  have hGbox : ∀ s c t, |((G s).circle c t).1 - K| ≤ R + δ ∧
      |((G s).circle c t).2.2 - K| ≤ R + δ := by
    intro s c t
    have h := hGnear s c t
    obtain ⟨h0, -, h2⟩ := hcoord c (2 * Real.pi * t)
    rw [hC, hM] at h
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at h
    obtain ⟨h3, -, h4⟩ := h
    rw [abs_le] at h0 h2
    rw [abs_lt] at h3 h4
    simp only [abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- general position
  obtain ⟨l, μ, hl, hμ, htr⟩ := exists_translate_isMorseWord hwC hγsm
    (fun τ h => by
      rw [hγd] at h
      exact proj_deriv_oval_ne_zero hε τ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    (fun τ τ' h => by
      obtain ⟨h1, h2⟩ : (γ τ).1 = (γ τ').1 ∧ (γ τ).2.2 = (γ τ').2.2 :=
        ⟨(congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩
      simp [γ] at h1 h2
      exact eq_of_oval_eq hε h1 h2)
    (a := K - A) (b := K + A) (lo := K - A) (hi := K + A) hδ
    (fun τ h => by
      rw [hγd] at h
      have h2 := (extremal_bounds hε hε1 ((deriv_oval_snd_snd hε τ).2.2.1 h)).2.1
      refine ⟨?_, fun hz => ?_⟩
      · rw [iteratedDeriv_succ',
          show deriv (fun u => (γ u).2.2) = deriv fun u => (oval ε u).2.2 from
            funext fun u => deriv_add_const K, ← iteratedDeriv_succ']
        exact iteratedDeriv_two_oval_ne_zero hε hε1 h
      · obtain ⟨h3, h4⟩ : K - A < (oval ε τ).2.2 + K ∧ (oval ε τ).2.2 + K < K + A := hz
        rw [← hA] at h2
        nlinarith)
    (fun τ τ' h h' hz => by
      rw [hγd] at h h'
      have hc1 := (deriv_oval_snd_snd hε τ).2.2.1 h
      have hc2 := (deriv_oval_snd_snd hε τ').2.2.1 h'
      simp [γ] at hz
      exact eq_of_oval_eq hε (by simp [oval, ovalDen, hc1, hc2]) hz)
    (fun τ τ' hz _ hx hx' => by
      obtain ⟨hx, -⟩ : K - A < (oval ε τ).1 + K ∧ _ := hx
      obtain ⟨hx', -⟩ : K - A < (oval ε τ').1 + K ∧ _ := hx'
      simp [γ] at hz
      exact eq_of_height_eq_of_neg_lt_fst hε hε1 hz (by linarith) (by linarith))
    (fun c σ => by
      obtain ⟨h0, h2⟩ := hGbox 1 c σ
      rw [abs_le] at h0 h2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  obtain ⟨d, hd⟩ : ∃ d : ℝ × ℝ × ℝ, d = (l, 0, μ) := ⟨_, rfl⟩
  have hmove : ∀ s τ, dist (γ τ + Real.smoothTransition s • d) (γ τ) < δ := fun s τ => by
    have hσ := Real.smoothTransition.nonneg s
    have hσ1 := Real.smoothTransition.le_one s
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hσ, hd]
    have : ‖((l, 0, μ) : ℝ × ℝ × ℝ)‖ < δ := by
      simp [Prod.norm_def, Real.norm_eq_abs, hl, hμ]
    nlinarith [norm_nonneg ((l, 0, μ) : ℝ × ℝ × ℝ)]
  -- the family of tangles
  have hfam : ∀ s, ∃ S : TangleB 0 (m + 1), S.width = (G s).width ∧ S.height = (G s).height ∧
      (S.circle 0 = fun τ => γ τ + Real.smoothTransition s • d) ∧
      ∀ c : Fin m, S.circle c.succ = (G s).circle c := by
    intro s
    refine exists_cons_circle (G s) (hγsm.add contDiff_const)
      (fun τ => by simp [hγper τ])
      (fun τ h => ?_) (fun τ τ' h => hγinj τ τ' (add_right_cancel h)) (fun τ => ?_)
      (fun τ c σ => hsep (γ τ) (mem_range_self τ) (C.circle c σ)
        (mem_iUnion.2 ⟨c, mem_range_self σ⟩) _ _ ((hmove s τ).trans_le hδ₀')
        ((hGnear s c σ).trans_le hδ₀'))
    · rw [deriv_add_const, hγd] at h
      exact proj_deriv_oval_ne_zero hε τ ⟨by rw [h]; rfl, by rw [h]; rfl⟩
    · have hb := oval_bounds hε τ
      have h1 : ε / ε ^ 2 ≤ 1 / ε ^ 2 := div_le_div_of_nonneg_right hε1 (by positivity)
      obtain ⟨ha, hb⟩ := hb
      have hm := hmove s τ
      rw [show (G s).width = 2 * K by rw [hG.1 s, hG0]; rfl,
        show (G s).height = 2 * K by rw [hG.2.1 s, hG0]; rfl]
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] at hm
      obtain ⟨hx, hy, hz⟩ := hm
      rw [abs_le] at ha hb
      have e1 : (γ τ).1 = (oval ε τ).1 + K := rfl
      have e2 : (γ τ).2.1 = 0 := add_zero 0
      have e3 : (γ τ).2.2 = (oval ε τ).2.2 + K := rfl
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  choose F hFw hFh hF0' hFs using hfam
  have hFsm : IsSmoothFamily F := by
    refine ⟨fun s => ?_, fun s => ?_, fun i => i.elim0, fun c => ?_⟩
    · rw [hFw, hFw]; exact hG.1 s
    · rw [hFh, hFh]; exact hG.2.1 s
    induction c using Fin.cases with
    | zero =>
      simp only [hF0']
      exact (hγsm.comp contDiff_snd).add
        (((Real.smoothTransition.contDiff.comp contDiff_fst)).smul contDiff_const)
    | succ c =>
      simp only [hFs]
      exact hG.2.2.2 c
  have hS0 : ∀ τ, (F 1).circle 0 τ = γ τ + (l, 0, μ) := fun τ => by
    rw [hF0']; simp [Real.smoothTransition.one, hd]
  obtain ⟨w, hw⟩ := htr (F 1) hS0 fun c σ => by rw [hFs]
  have hvel : deriv ((F 1).circle 0) = deriv (oval ε) := by
    rw [hF0', ← hγd]
    exact funext fun τ => deriv_add_const _
  have hiso₂ : M = circleLink3 (F 0) := Knot.Link.ext fun i t => by
    rw [circleLink3_apply]
    induction i using Fin.cases with
    | zero =>
      rw [hF0']
      simp only [Real.smoothTransition.zero, zero_smul, add_zero, ← hγ]
      ext j; fin_cases j <;> simp
    | succ c =>
      rw [hFs, hG0, hC, show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
      ext j; fin_cases j <;> simp
  have htop := height_oval_top hε hε1
  rw [← hA] at htop
  have hl' := abs_lt.1 hl
  have hμ' := abs_lt.1 hμ
  have hz : ∀ τ, circleHeight (F 1) 0 τ = (oval ε τ).2.2 + K + μ := fun τ => by
    show ((F 1).circle 0 τ).2.2 = _
    rw [hS0]; rfl
  refine ⟨F 1, w, -ovalTop ε, ovalTop ε, hw, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith [(ovalTop_mem_Ioo hε).1]
  · linarith [(ovalTop_mem_Ioo hε).2]
  · intro τ hτ
    rw [hvel]
    exact (deriv_oval_snd_snd hε τ).1.2 (lt_cos_of_mem_Ioo hε hτ)
  · intro τ hτ
    rw [hvel]
    exact (deriv_oval_snd_snd hε τ).2.1.2
      (cos_lt_of_mem_Ioo hε ⟨hτ.1, by linarith [hτ.2]⟩)
  · intro τ hτ c σ hzeq hne
    rw [hS0]
    induction c using Fin.cases with
    | zero =>
      rw [hS0, hS0] at hzeq hne
      rw [hS0]
      have h := oval_fst_lt_of_height_eq hε hτ (σ := σ) (by simpa [γ] using hzeq)
        fun e => hne (by simp [γ, e])
      simpa [γ] using h
    | succ c =>
      have hx := oval_fst_lt_of_mem_Ioo hε hε1 hτ
      rw [← hA] at hx
      have := abs_le.1 (hGbox 1 c σ).1
      rw [hFs]
      show (γ τ).1 + l < _
      show (oval ε τ).1 + K + l < _
      linarith
  · intro c σ hc
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hc
    have := abs_le.1 (hGbox 1 c σ).2
    rw [hz, hz, hFs, htop.2]
    constructor <;> linarith
  · rw [hvel]; exact (deriv_oval_top hε).2
  · rw [hvel]; exact (deriv_oval_top hε).1
  · rw [hiso₂] at hiso₁
    exact hiso₁.trans (hFsm.isotopic_circleLink.map ofBoxSpace ofBoxSpace.contDiff.contMDiff
      ofBoxSpace_injective fun x => by
        rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
        exact ofBoxSpace_injective)

/-- **Straightening.** A link whose first component is unknotted is isotopic to the link of a
tangle that reads as a minimum and a maximum of this component, joined by a branch at the far
left and by a branch that only moves sideways among the other strands. -/
theorem exists_isLineWord_of_isotopicB_unknot (L : Link3 (m + 1))
    (hL : (L.component 0).IsotopicB Knot.unknot) :
    ∃ (S : TangleB 0 (m + 1)) (W : List (Slab RibbonCat.sig)) (ζ : ℝ),
      IsLineWord true ([], []) W ([], []) ∧
      S.IsMorseWord
        (⟨[], .cup false, []⟩ :: (W.map (Slab.addLeft [false]) ++ [⟨[], .cap true, []⟩])) ∧
      0 < ζ ∧ ζ < S.height ∧
      S.IsWordIn 0 S.width 0 ζ [] [⟨[], .cup false, []⟩] ∧
      S.IsWordIn 0 S.width ζ S.height [] (W.map (Slab.addLeft [false]) ++ [⟨[], .cap true, []⟩]) ∧
      IsPointAt S ζ 0 0 ∧ L.IsotopicB (circleLink3 S) := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := hL.exists_diffeomorph_family
  have hiso₁ : L.IsotopicB (L.mapDiffeo (ψ 1)) :=
    Knot.Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
  obtain ⟨R, hR, hoval⟩ := exists_isotopicB_oval (L.mapDiffeo (ψ 1)) fun t => hψ1 0 t
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (4 * (R + 3)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεR : R + 3 ≤ 1 / (4 * ε) := le_of_eq (by rw [hε]; field_simp)
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  obtain ⟨L', hiso₂, hU, hLR⟩ := hoval ε hε0 hε1
  obtain ⟨S, w, τb, τt, hw, hS, hrange, hb, ht, hiso₃⟩ := exists_isLineCurve hε0 hε1 hR hεR hU hLR
  obtain ⟨W, rfl, hW⟩ := hS.exists_eq_of_isMorseWord hw hrange
  obtain ⟨ζ, hζ0, hζ1, hlo, hhi⟩ := exists_cut_of_isWordIn_append S.height_pos
    (w := [⟨[], .cup false, []⟩]) hw
  obtain ⟨l, hl⟩ := hhi.exists_isLevelWord_left hζ1.le
  have hbot := hw.isLevelWord_botWord
  rw [show S.botWord = [] from TangleB.faceWord_of_no_arcs _ false] at hbot
  obtain rfl : l = [false, true] :=
    isPath_tgt_unique (hlo.isPath hζ0.le le_rfl hζ1.le hbot hl) ⟨rfl, rfl⟩
  exact ⟨S, W, ζ, hW, hw, hζ0, hζ1, hlo, hhi, hS.isPointAt_zero hrange hb ht hl,
    hiso₁.trans (hiso₂.trans hiso₃)⟩

end SkeinStructure.LoopExpansion
