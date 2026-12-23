import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes of the levels of the slab

An increasing change of the levels that fixes the two faces carries a slab band to a homotopic
one. It can be affine on an interval of levels, so a part of a band between two levels is changed
as a whole band is.

## Main definitions

* `Canon.IsLevelReparam`, `Canon.levelPoint`

## Main results

* `Canon.IsSlabBand.exists_levelPoint`
* `Canon.exists_isLevelReparam_eqOn`, `Canon.exists_isLevelReparam_ends`,
  `Canon.IsLevelReparam.exists_inverse`
* `Canon.SlabHomotopic.eventually_companion_window`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {φ : ℝ → ℝ}

/-- A change of the levels that increases between the faces and fixes them. -/
structure IsLevelReparam (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  deriv_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv φ z
  map_zero : φ 0 = 0
  map_one : φ 1 = 1

/-- A point with its vector after a change of the levels. -/
def levelPoint (φ : ℝ → ℝ) (x : E × E) : E × E :=
  (!₂[x.1 0, x.1 1, φ (x.1 2)], !₂[x.2 0, x.2 1, deriv φ (x.1 2) * x.2 2])

/-- The levels of a band are those of the slab. -/
lemma IsSlabBand.apply_two_mem_Icc (h : IsSlabBand e γ W) (c : Fin a ⊕ Fin l) {t : ℝ}
    (ht : t ∈ slabTimes c) : γ c t 2 ∈ Icc (0 : ℝ) 1 := by
  rcases c with i | i
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with rfl | rfl | h'
    · have := h.end_height i 0
      simp only [Fin.val_zero, Nat.cast_zero] at this
      rw [this, tangleBoundaryPoint_two]
      split_ifs <;> norm_num
    · have := h.end_height i 1
      simp only [Fin.val_one, Nat.cast_one] at this
      rw [this, tangleBoundaryPoint_two]
      split_ifs <;> norm_num
    · exact Ioo_subset_Icc_self (h.arc_mem_slab i t h')
  · exact Ioo_subset_Icc_self (h.circle_mem_slab i t)

namespace IsLevelReparam

lemma strictMonoOn (hφ : IsLevelReparam φ) : StrictMonoOn φ (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ.contDiff.continuous.continuousOn
    fun z hz => hφ.deriv_pos z (interior_subset hz)

lemma mem_Ioo (hφ : IsLevelReparam φ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : φ z ∈ Ioo (0 : ℝ) 1 := by
  have hI := Ioo_subset_Icc_self hz
  exact ⟨hφ.map_zero.symm.trans_lt (hφ.strictMonoOn ⟨le_rfl, zero_le_one⟩ hI hz.1),
    (hφ.strictMonoOn hI ⟨zero_le_one, le_rfl⟩ hz.2).trans_eq hφ.map_one⟩

/-- A change of levels joined to the identity. -/
lemma segment (hφ : IsLevelReparam φ) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    IsLevelReparam fun z => (1 - s) * z + s * φ z where
  contDiff := (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ.contDiff)
  deriv_pos z hz := by
    have hd := (hφ.contDiff.differentiable (by simp) z).hasDerivAt
    rw [HasDerivAt.deriv (((hasDerivAt_id' z).const_mul (1 - s)).fun_add (hd.const_mul s))]
    rcases h₀.eq_or_lt with rfl | h
    · norm_num
    · nlinarith [mul_pos h (hφ.deriv_pos z hz)]
  map_zero := by simp [hφ.map_zero]
  map_one := by simp [hφ.map_one]

end IsLevelReparam

/-- A band after a change of the levels is a band. -/
theorem IsSlabBand.levelPoint (h : IsSlabBand e γ W) (hφ : IsLevelReparam φ) :
    IsSlabBand e (fun c t => (Canon.levelPoint φ (γ c t, W c t)).1)
      fun c t => (Canon.levelPoint φ (γ c t, W c t)).2 := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hd : ∀ c, ∀ t ∈ slabTimes c, ∀ j : Fin 3,
      derivWithin (fun s => (Canon.levelPoint φ (γ c s, W c s)).1) (slabTimes c) t j =
        if j = 2 then deriv φ (γ c t 2) * derivWithin (γ c) (slabTimes c) t 2
        else derivWithin (γ c) (slabTimes c) t j := fun c t ht j => by
    have hγ := ((h.smooth c).differentiableOn (by simp) t ht).hasDerivWithinAt
    have hj : ∀ i : Fin 3, HasDerivWithinAt (fun s => γ c s i)
        (derivWithin (γ c) (slabTimes c) t i) (slabTimes c) t := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hγ
    have h2 := (hφ.contDiff.differentiable (by simp) (γ c t 2)).hasDerivAt.comp_hasDerivWithinAt t
      (hj 2)
    have hu := uniqueDiffOn_slabTimes c t ht
    have hpoint : DifferentiableWithinAt ℝ (fun s => (Canon.levelPoint φ (γ c s, W c s)).1)
        (slabTimes c) t := differentiableWithinAt_euclidean.2 fun i => by
      fin_cases i
      exacts [(hj 0).differentiableWithinAt, (hj 1).differentiableWithinAt,
        h2.differentiableWithinAt]
    have := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
      hpoint.hasDerivWithinAt).derivWithin hu
    fin_cases j
    · exact this.symm.trans ((hj 0).derivWithin hu)
    · exact this.symm.trans ((hj 1).derivWithin hu)
    · exact this.symm.trans (h2.derivWithin hu)
  exact
  { smooth := fun c => contDiffOn_euclidean.2 fun i => by
      have hc := contDiffOn_euclidean.1 (h.smooth c)
      fin_cases i
      exacts [hc 0, hc 1, hφ.contDiff.comp_contDiffOn (hc 2)]
    smooth_field := fun c => contDiffOn_euclidean.2 fun i => by
      have hc := contDiffOn_euclidean.1 (h.smooth c)
      have hw := contDiffOn_euclidean.1 (h.smooth_field c)
      fin_cases i
      exacts [hw 0, hw 1, ((contDiff_infty_iff_deriv.1 hφ.contDiff).2.comp_contDiffOn
        (hc 2)).mul (hw 2)]
    periodic := fun i t => by simp only [h.periodic i t, h.periodic_field i t]
    periodic_field := fun i t => by simp only [h.periodic i t, h.periodic_field i t]
    independent := fun c t ht => by
      refine LinearIndependent.pair_iff.2 fun x y he =>
        LinearIndependent.pair_iff.1 (h.independent c t ht) x y (PiLp.ext fun j => ?_)
      have := congrArg (fun v : E => v j) he
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hd c t ht] at this ⊢
      fin_cases j
      · simpa [Canon.levelPoint] using this
      · simpa [Canon.levelPoint] using this
      · simp [Canon.levelPoint] at this
        have h2 : deriv φ (γ c t 2) *
            (x * derivWithin (γ c) (slabTimes c) t 2 + y * W c t 2) = 0 := by
          linear_combination this
        exact (mul_eq_zero.1 h2).resolve_left (hφ.deriv_pos _ (h.apply_two_mem_Icc c ht)).ne'
    eq_imp := fun c d s hs t ht he => h.eq_imp c d s hs t ht <| PiLp.ext fun j => by
      have := congrArg (fun v : E => v j) he
      fin_cases j
      · simpa [Canon.levelPoint] using this
      · simpa [Canon.levelPoint] using this
      · exact hφ.strictMonoOn.injOn (h.apply_two_mem_Icc c hs) (h.apply_two_mem_Icc d ht)
          (by simpa [Canon.levelPoint] using this)
    arc_mem_slab := fun i t ht => by
      simpa [Canon.levelPoint] using hφ.mem_Ioo (h.arc_mem_slab i t ht)
    circle_mem_slab := fun i t => by
      simpa [Canon.levelPoint] using hφ.mem_Ioo (h.circle_mem_slab i t)
    end_height := fun i b => by
      simp only [Canon.levelPoint, h.end_height i b]
      rw [tangleBoundaryPoint_two]
      split_ifs <;> simp [hφ.map_zero, hφ.map_one]
    bottom_strictMono := fun j k hjk => by
      simpa [Canon.levelPoint] using h.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simpa [Canon.levelPoint] using h.top_strictMono hjk
    transverse := fun i b => by
      have hs : Icc (0 : ℝ) 1 = slabTimes (.inl i : Fin a ⊕ Fin l) := rfl
      have ht := h.transverse i b
      have := mul_pos (hφ.deriv_pos _ (h.apply_two_mem_Icc (.inl i) (hb b))) ht
      rw [hs, hd (.inl i) _ (hb b) 2, if_pos rfl, ← hs]
      linarith
    end_field := fun i b => by simpa [Canon.levelPoint] using ⟨.inr (h.end_field i b).1,
      (h.end_field i b).2⟩ }

/-- A change of the levels is made by a homotopy. -/
theorem IsSlabBand.exists_levelPoint (h : IsSlabBand e γ W) (hφ : IsLevelReparam φ) :
    ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      slabFramedPoints γ' W' = Canon.levelPoint φ '' slabFramedPoints γ W := by
  set σ : ℝ → ℝ := Real.smoothTransition
  set f : ℝ → ℝ → ℝ := fun u z => (1 - σ u) * z + σ u * φ z with hf
  have hfu : ∀ u, IsLevelReparam (f u) := fun u =>
    hφ.segment (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
  have hdf : ∀ u z, deriv (f u) z = (1 - σ u) + σ u * deriv φ z := fun u z => by
    have hd := (hφ.contDiff.differentiable (by simp) z).hasDerivAt
    rw [hf, HasDerivAt.deriv (((hasDerivAt_id' z).const_mul (1 - σ u)).fun_add
      (hd.const_mul (σ u))), mul_one]
  refine ⟨_, _, h.levelPoint hφ, ⟨fun c p => (Canon.levelPoint (f p.1) (γ c p.2, W c p.2)).1,
    fun c p => (Canon.levelPoint (f p.1) (γ c p.2, W c p.2)).2,
    ⟨fun c => ?_, fun c => ?_, fun u => h.levelPoint (hfu u)⟩, fun c t _ => ?_⟩, ?_⟩
  · have hc : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ c p.2 i) (univ ×ˢ slabTimes c) :=
      fun i => (contDiffOn_euclidean.1 (h.smooth c) i).comp contDiff_snd.contDiffOn
        fun _ hp => hp.2
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => σ p.1) (univ ×ˢ slabTimes c) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hc 0, hc 1, ((contDiffOn_const.sub hs).mul (hc 2)).add
      (hs.mul (hφ.contDiff.comp_contDiffOn (hc 2)))]
  · have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ c p.2 2) (univ ×ˢ slabTimes c) :=
      (contDiffOn_euclidean.1 (h.smooth c) 2).comp contDiff_snd.contDiffOn fun _ hp => hp.2
    have hw : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W c p.2 i) (univ ×ˢ slabTimes c) :=
      fun i => (contDiffOn_euclidean.1 (h.smooth_field c) i).comp contDiff_snd.contDiffOn
        fun _ hp => hp.2
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => σ p.1) (univ ×ˢ slabTimes c) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact hw 0
    · exact hw 1
    · refine ((((contDiffOn_const (c := (1 : ℝ))).sub hs).add (hs.mul
        ((contDiff_infty_iff_deriv.1 hφ.contDiff).2.comp_contDiffOn hc))).mul (hw 2)).congr
        fun p _ => ?_
      simp [Canon.levelPoint, hdf]
  · have h0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    have h1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    refine ⟨⟨PiLp.ext fun i => ?_, PiLp.ext fun i => ?_⟩, PiLp.ext fun i => ?_,
      PiLp.ext fun i => ?_⟩ <;>
      fin_cases i <;> simp [Canon.levelPoint, hf, h0, h1]
  · simp only [slabFramedPoints, image_iUnion, image_image]

/-- Two functions that agree near a point are glued there. -/
private lemma exists_glued {f g : ℝ → ℝ} {c : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f =ᶠ[𝓝 c] g) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t ≤ c, k =ᶠ[𝓝 t] f) ∧ ∀ t, c ≤ t → k =ᶠ[𝓝 t] g := by
  classical
  set k : ℝ → ℝ := fun t => if t ≤ c then f t else g t
  have hl : ∀ t < c, k =ᶠ[𝓝 t] f := fun t ht =>
    (eventually_lt_nhds ht).mono fun s hs => if_pos hs.le
  have hr : ∀ t, c < t → k =ᶠ[𝓝 t] g := fun t ht =>
    (eventually_gt_nhds ht).mono fun s hs => if_neg hs.not_ge
  have hc : k =ᶠ[𝓝 c] f := h.mono fun s hs => by
    simp only [k]
    split_ifs
    exacts [rfl, hs.symm]
  have h1 : ∀ t ≤ c, k =ᶠ[𝓝 t] f := fun t ht => ht.eq_or_lt.elim (fun e => e ▸ hc) (hl t)
  refine ⟨k, contDiff_iff_contDiffAt.2 fun t => ?_, h1,
    fun t ht => ht.eq_or_lt.elim (fun e => e ▸ hc.trans h) (hr t)⟩
  rcases le_or_gt t c with ht | ht
  exacts [hf.contDiffAt.congr_of_eventuallyEq (h1 t ht),
    hg.contDiffAt.congr_of_eventuallyEq (hr t ht)]

private lemma deriv_affine (p q z : ℝ) : deriv (fun z : ℝ => p * z + q) z = p := by simp

/-- A change of the levels can be affine on an interval of levels. -/
theorem exists_isLevelReparam_eqOn {p q a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hp : 0 < p) (hpa : 0 < p * a + q) (hpb : p * b + q < 1) :
    ∃ φ, IsLevelReparam φ ∧
      (∀ z ∈ Icc a b, φ z = p * z + q ∧ deriv φ z = p) := by
  set f : ℝ → ℝ := fun z => p * z + q
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add contDiff_const
  have hdf : ∀ z, deriv f z = p := deriv_affine p q
  obtain ⟨h₁, hh₁, h₁0, h₁a, h₁d⟩ := exists_increasing_germs (f := id) (g := f) ha isOpen_univ
    (mem_univ _) contDiff_id.contDiffOn isOpen_univ (mem_univ _) hf.contDiffOn (by simp)
    (by rw [hdf]; exact hp) hpa
  obtain ⟨h₂, hh₂, h₂b, h₂1, h₂d⟩ := exists_increasing_germs (f := f) (g := id) hb isOpen_univ
    (mem_univ _) hf.contDiffOn isOpen_univ (mem_univ _) contDiff_id.contDiffOn
    (by rw [hdf]; exact hp) (by simp) hpb
  obtain ⟨k, hk, hkl, hkr⟩ := exists_glued hh₁ hf h₁a
  obtain ⟨φ, hφ, hφl, hφr⟩ := exists_glued hk hh₂ ((hkr b hab).trans h₂b.symm)
  have hlow : ∀ z ≤ a, φ =ᶠ[𝓝 z] h₁ := fun z hz => (hφl z (hz.trans hab)).trans (hkl z hz)
  have hmid : ∀ z ∈ Icc a b, φ =ᶠ[𝓝 z] f := fun z hz => (hφl z hz.2).trans (hkr z hz.1)
  refine ⟨φ, ⟨hφ, fun z hz => ?_, ?_, ?_⟩, fun z hz =>
    ⟨(hmid z hz).eq_of_nhds, (hmid z hz).deriv_eq.trans (hdf z)⟩⟩
  · rcases le_or_gt z a with h | h
    · exact (hlow z h).deriv_eq ▸ h₁d z ⟨hz.1, h⟩
    rcases le_or_gt z b with h' | h'
    · exact (hmid z ⟨h.le, h'⟩).deriv_eq ▸ (hdf z).symm ▸ hp
    · exact (hφr z h'.le).deriv_eq ▸ h₂d z ⟨h'.le, hz.2⟩
  · exact (hlow 0 ha.le).eq_of_nhds.trans h₁0.eq_of_nhds
  · exact (hφr 1 hb.le).eq_of_nhds.trans h₂1.eq_of_nhds

/-- A change of the levels can be affine near both faces. -/
theorem exists_isLevelReparam_ends {p r a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hp : 0 < p) (hr : 0 < r) (hlt : p * a < 1 - r * (1 - b)) :
    ∃ φ, IsLevelReparam φ ∧ (∀ z ∈ Icc 0 a, φ z = p * z ∧ deriv φ z = p) ∧
      ∀ z ∈ Icc b 1, φ z = 1 - r * (1 - z) ∧ deriv φ z = r := by
  set f : ℝ → ℝ := fun z => p * z
  set g : ℝ → ℝ := fun z => r * z + (1 - r) with hgdef
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_id
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul contDiff_id).add contDiff_const
  have hdf : ∀ z, deriv f z = p := fun z => by simp [f]
  have hdg : ∀ z, deriv g z = r := deriv_affine r (1 - r)
  have hgz : ∀ z, g z = 1 - r * (1 - z) := fun z => by rw [hgdef]; ring
  obtain ⟨h, hh, hha, hhb, hhd⟩ := exists_increasing_germs (f := f) (g := g) hab isOpen_univ
    (mem_univ _) hf.contDiffOn isOpen_univ (mem_univ _) hg.contDiffOn
    (by rw [hdf]; exact hp) (by rw [hdg]; exact hr) (by rw [hgz]; exact hlt)
  obtain ⟨k, hk, hkl, hkr⟩ := exists_glued hf hh hha.symm
  obtain ⟨φ, hφ, hφl, hφr⟩ := exists_glued hk hg ((hkr b hab.le).trans hhb)
  have hlow : ∀ z ≤ a, φ =ᶠ[𝓝 z] f := fun z hz => (hφl z (hz.trans hab.le)).trans (hkl z hz)
  refine ⟨φ, ⟨hφ, fun z _ => ?_, ?_, ?_⟩, fun z hz =>
    ⟨(hlow z hz.2).eq_of_nhds, (hlow z hz.2).deriv_eq.trans (hdf z)⟩, fun z hz =>
    ⟨(hφr z hz.1).eq_of_nhds.trans (hgz z), (hφr z hz.1).deriv_eq.trans (hdg z)⟩⟩
  · rcases le_or_gt z a with h' | h'
    · exact (hlow z h').deriv_eq ▸ (hdf z).symm ▸ hp
    rcases le_or_gt z b with h'' | h''
    · exact ((hφl z h'').trans (hkr z h'.le)).deriv_eq ▸ hhd z ⟨h'.le, h''⟩
    · exact (hφr z h''.le).deriv_eq ▸ (hdg z).symm ▸ hr
  · rw [(hlow 0 ha).eq_of_nhds]; simp [f]
  · rw [(hφr 1 hb).eq_of_nhds, hgz]; ring

/-- A change of the levels has a smooth increasing inverse. -/
theorem IsLevelReparam.exists_inverse (hφ : IsLevelReparam φ) :
    ∃ ψ, IsLevelReparam ψ ∧
      ∀ z ∈ Icc (0 : ℝ) 1, ψ (φ z) = z ∧ deriv ψ (φ z) * deriv φ z = 1 := by
  obtain ⟨H, hH, hHd, hHs, hHe⟩ := exists_extension_deriv_pos isOpen_univ (zero_le_one (α := ℝ))
    (subset_univ _) hφ.contDiff.contDiffOn hφ.deriv_pos
  set F := ((strictMono_of_deriv_pos hHd).orderIsoOfSurjective H hHs).toHomeomorph
  set ψ : ℝ → ℝ := ⇑F.symm
  have hψ : ContDiff ℝ ∞ ψ := F.contDiff_symm_deriv (fun z => (hHd z).ne')
    (fun z => (hH.differentiable (by simp) z).hasDerivAt) hH
  have hinv : ∀ z, ψ (H z) = z := F.symm_apply_apply
  have hder : ∀ z, deriv ψ (H z) * deriv H z = 1 := fun z => by
    have hc := (hψ.differentiable (by simp) (H z)).hasDerivAt.comp z
      (hH.differentiable (by simp) z).hasDerivAt
    rw [funext hinv (f := ψ ∘ H) (g := id)] at hc
    exact hc.unique (hasDerivAt_id z)
  have hdφ : ∀ z ∈ Icc (0 : ℝ) 1, deriv H z = deriv φ z := fun z hz => by
    have hu := uniqueDiffOn_Icc_zero_one z hz
    rw [← (hH.differentiable (by simp) z).derivWithin hu,
      ← (hφ.contDiff.differentiable (by simp) z).derivWithin hu]
    exact derivWithin_congr hHe (hHe hz)
  refine ⟨ψ, ⟨hψ, fun y _ => ?_, ?_, ?_⟩, fun z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := hHs y
    exact (mul_pos_iff_of_pos_right (hHd z)).1 ((hder z).symm ▸ one_pos)
  · simpa [hHe (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), hφ.map_zero] using hinv 0
  · simpa [hHe (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), hφ.map_one] using hinv 1
  · rw [← hHe hz, ← hdφ z hz]
    exact ⟨hinv z, hder z⟩

/-- A straight band with a homotopy to another can be replaced inside a band that holds its middle
part in a window of levels, the rest of the band staying. -/
theorem SlabHomotopic.eventually_companion_window {X U X' U' : Fin a ⊕ Fin l → ℝ → E}
    (hX : IsStraightBand e X U) (hX' : IsStraightBand e X' U')
    (h : SlabHomotopic e (X, U) (X', U')) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {a' l' n' m' : ℕ} {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}
      {κ V : Fin a' ⊕ Fin l' → ℝ → E} {p q : ℝ}, 0 < p → 0 ≤ q → p + q ≤ 1 →
      IsSlabBand e' κ V →
      slabFramedPoints κ V ∩ {x | x.1 2 ∈ Ioo (p * η + q) (p * (1 - η) + q)} =
        Canon.levelPoint (fun z => p * z + q) '' (slabFramedPoints X U ∩ slabCore η) →
      ∃ κ' V', IsSlabBand e' κ' V' ∧ SlabHomotopic e' (κ, V) (κ', V') ∧
        slabFramedPoints κ' V' =
          slabFramedPoints κ V \ {x | x.1 2 ∈ Ioo (p * η + q) (p * (1 - η) + q)} ∪
            Canon.levelPoint (fun z => p * z + q) '' (slabFramedPoints X' U' ∩ slabCore η) := by
  filter_upwards [h.eventually_companion hX hX', Ioo_mem_nhdsGT (one_half_pos (α := ℝ))]
    with η hη hη'
  intro a' l' n' m' e' κ V p q hp hq hpq hκ hwin
  set f : ℝ → ℝ := fun z => p * z + q
  set N : Set (E × E) := {x | x.1 2 ∈ Ioo (p * η + q) (p * (1 - η) + q)}
  have hlo : 0 < p * η + q := by nlinarith [hη'.1]
  have hhi : p * (1 - η) + q < 1 := by nlinarith [hη'.1]
  have hmid : p * η + q ≤ p * (1 - η) + q := by nlinarith [hη'.2]
  obtain ⟨φ, hφ, hφe⟩ := exists_isLevelReparam_eqOn (p := 1 / p) (q := -q / p) hlo hmid hhi
    (one_div_pos.2 hp)
    (by rw [show 1 / p * (p * η + q) + -q / p = η by field_simp; ring]; exact hη'.1)
    (by rw [show 1 / p * (p * (1 - η) + q) + -q / p = 1 - η by field_simp; ring]
        linarith [hη'.1])
  obtain ⟨ψ, hψ, hψe⟩ := hφ.exists_inverse
  have hfI : ∀ z ∈ Icc η (1 - η), f z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨by nlinarith [hz.1, hlo], by nlinarith [hz.2, hhi]⟩
  have hφf : ∀ z ∈ Icc η (1 - η), φ (f z) = z ∧ deriv φ (f z) = 1 / p := fun z hz => by
    obtain ⟨h1, h2⟩ := hφe (f z) ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    exact ⟨by rw [h1]; simp only [f]; field_simp; ring, h2⟩
  have hψf : ∀ z ∈ Icc η (1 - η), ψ z = f z ∧ deriv ψ z = p := fun z hz => by
    obtain ⟨h1, h2⟩ := hψe (f z) (hfI z hz)
    obtain ⟨h3, h4⟩ := hφf z hz
    rw [h3] at h1 h2
    rw [h4] at h2
    exact ⟨h1, by field_simp at h2; linarith⟩
  -- the window becomes the core
  have hcore : ∀ z ∈ Icc (0 : ℝ) 1,
      φ z ∈ Ioo η (1 - η) ↔ z ∈ Ioo (p * η + q) (p * (1 - η) + q) := fun z hz => by
    have hl : η ∈ Icc η (1 - η) := ⟨le_rfl, by linarith [hη'.2]⟩
    have hr : 1 - η ∈ Icc η (1 - η) := ⟨by linarith [hη'.2], le_rfl⟩
    nth_rw 1 [← (hφf η hl).1]
    nth_rw 1 [← (hφf (1 - η) hr).1]
    rw [mem_Ioo, mem_Ioo, hφ.strictMonoOn.lt_iff_lt (hfI η hl) hz,
      hφ.strictMonoOn.lt_iff_lt hz (hfI _ hr)]
  have hK : ∀ x ∈ slabFramedPoints κ V, x.1 2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨c, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    exact hκ.apply_two_mem_Icc c ht
  have hback : ∀ x : E × E, x.1 2 ∈ Icc (0 : ℝ) 1 →
      Canon.levelPoint ψ (Canon.levelPoint φ x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := hψe _ hx
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [Canon.levelPoint, h1, ← mul_assoc, h2]
  have hin : ∀ x ∈ slabCore η, Canon.levelPoint ψ x = Canon.levelPoint f x := fun x hx => by
    obtain ⟨h1, h2⟩ := hψf _ (Ioo_subset_Icc_self hx)
    simp only [Canon.levelPoint, h1, h2, f, deriv_affine]
  have hout : ∀ x ∈ slabCore η, Canon.levelPoint φ (Canon.levelPoint f x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := hφf _ (Ioo_subset_Icc_self hx)
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [Canon.levelPoint, h1, h2, show deriv f (x.1 2) = p from deriv_affine _ _ _, hp.ne']
  obtain ⟨κ₁, V₁, hκ₁, h₁, hpts₁⟩ := hκ.exists_levelPoint hφ
  have hsplit : ∀ x ∈ slabFramedPoints κ V, Canon.levelPoint φ x ∈ slabCore η ↔ x ∈ N :=
    fun x hx => by simpa [slabCore, Canon.levelPoint, N] using hcore _ (hK x hx)
  obtain ⟨κ₂, V₂, hκ₂, h₂, hpts₂⟩ := hη hκ₁ (by
    rw [hpts₁]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨z, hz, rfl⟩ := hwin.subset ⟨hx, (hsplit x hx).1 hy⟩
      rw [hout z hz.2]
      exact hz
    · intro hy
      obtain ⟨hx, -⟩ := hwin.superset (mem_image_of_mem _ hy)
      exact ⟨⟨_, hx, hout y hy.2⟩, hy.2⟩)
  obtain ⟨κ₃, V₃, hκ₃, h₃, hpts₃⟩ := hκ₂.exists_levelPoint hψ
  refine ⟨κ₃, V₃, hκ₃, (h₁.trans h₂).trans h₃, ?_⟩
  rw [hpts₃, hpts₂, image_union, hpts₁]
  refine congrArg₂ (· ∪ ·) (Set.ext fun y => ⟨?_, fun ⟨hy, hN⟩ => ?_⟩)
    (image_congr fun x hx => hin x hx.2)
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hn⟩, rfl⟩
    rw [hback x (hK x hx)]
    exact ⟨hx, fun hN => hn ((hsplit x hx).2 hN)⟩
  · exact ⟨_, ⟨mem_image_of_mem _ hy, fun hn => hN ((hsplit y hy).1 hn)⟩, hback y (hK y hy)⟩

end Canon

end
