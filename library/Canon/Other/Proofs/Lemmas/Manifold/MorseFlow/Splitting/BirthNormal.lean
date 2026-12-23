import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthLimit

/-!
# Normal linear coordinates at a birth

At a degenerate point of a family which is not bad the kernel of the second derivative is a line.
With the first coordinate along it and an orthogonal basis on a complement, after scaling time and
values, the family is normal.

## Main results

* `exists_isNormalBirth_of_isBirthJet`: the coordinates and scales.
-/

noncomputable section

open Set Filter Function Module Canon.BirthJet Canon.BirthModel
open scoped ContDiff Topology

namespace Canon

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × E → ℝ} {U : Set (ℝ × E)}

/-- The third derivative along a vector is odd in it. -/
theorem BirthJet.dir_dir_dir_smul (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {z : ℝ × E}
    (hz : z ∈ U) (a : ℝ) (v : E) :
    dir (a • v) (dir (a • v) (dir (a • v) g)) z = a ^ 3 * dir v (dir v (dir v g)) z := by
  have e : ∀ (K : ℝ × E → ℝ), dir (a • v) K = a • dir v K := fun K =>
    funext fun y => by simp [dir]
  have d₁ := contDiffOn_dir hU hg v
  have e₂ : dir v (a • dir v g) =ᶠ[𝓝 z] a • dir v (dir v g) := eventuallyEq_dir_smul hU d₁ hz a v
  rw [e g, e, e, Pi.smul_apply]
  have e₃ : a • dir v (a • dir v g) =ᶠ[𝓝 z] (a * a) • dir v (dir v g) :=
    e₂.mono fun y hy => by simp [hy, mul_assoc]
  rw [(eventuallyEq_dir e₃ v).self_of_nhds,
    (eventuallyEq_dir_smul hU (contDiffOn_dir hU d₁ v) hz (a * a) v).self_of_nhds]
  simp
  ring

/-- The derivatives in space and time of a family read in affine coordinates. -/
theorem BirthJet.dir_comp_affine (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (c t₀ κ : ℝ) (y₀ : E)
    (L : E →L[ℝ] E) (v : E) {w : ℝ × E} (hw : (t₀ + κ * w.1, y₀ + L w.2) ∈ U) :
    dir v (fun q => c * g (t₀ + κ * q.1, y₀ + L q.2)) w =
        c * dir (L v) g (t₀ + κ * w.1, y₀ + L w.2) ∧
      timeD (fun q => c * g (t₀ + κ * q.1, y₀ + L q.2)) w =
        c * κ * timeD g (t₀ + κ * w.1, y₀ + L w.2) := by
  have h := ((differentiableAt_of_mem hU hg hw).hasFDerivAt.comp
    (f := fun q : ℝ × E => (t₀ + κ * q.1, y₀ + L q.2)) w
    (((hasFDerivAt_fst.const_mul κ).const_add t₀).prodMk
      ((L.hasFDerivAt.comp w hasFDerivAt_snd).const_add y₀))).const_mul c
  have hd : fderiv ℝ (fun q => c * g (t₀ + κ * q.1, y₀ + L q.2)) w = _ := h.fderiv
  refine ⟨by simp [dir, spaceD, hd], ?_⟩
  have hk : fderiv ℝ g (t₀ + κ * w.1, y₀ + L w.2) (κ, 0) =
      κ * fderiv ℝ g (t₀ + κ * w.1, y₀ + L w.2) (1, 0) := by
    conv_rhs => rw [← smul_eq_mul, ← map_smul]
    simp
  simp [timeD, hd, hk, mul_assoc]

end Linear

/-- At a birth there are linear coordinates and scales in which it is normal. -/
theorem exists_isNormalBirth_of_isBirthJet {g : ℝ × Space → ℝ} {T : Set Space} (hT : IsOpen T)
    (hg : ContDiffOn ℝ ∞ g (univ ×ˢ T)) {t₀ : ℝ} {y₀ : Space} (hy : y₀ ∈ T)
    (hb : IsBirthJet g (t₀, y₀)) :
    ∃ (s s' c κ : ℝ) (L : Space ≃L[ℝ] Space), s ^ 2 = 1 ∧ s' ^ 2 = 1 ∧ 0 < c ∧ κ ≠ 0 ∧
      IsNormalBirth (fun q => c * g (t₀ + κ * q.1, y₀ + L q.2))
        ((fun p => y₀ + L p) ⁻¹' T) s s' := by
  classical
  set U : Set (ℝ × Space) := univ ×ˢ T
  have hU : IsOpen U := isOpen_univ.prod hT
  have hz : (t₀, y₀) ∈ U := ⟨trivial, hy⟩
  let B : LinearMap.BilinForm ℝ Space :=
    LinearMap.mk₂ ℝ (fun x y => spaceD (dir y g) (t₀, y₀) x)
      (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
      (fun x y y' => by
        show spaceD (dir (y + y') g) _ x = _
        rw [show dir (y + y') g = dir y g + dir y' g from funext fun q => by simp [dir],
          spaceD_add (differentiableAt_of_mem hU (contDiffOn_dir hU hg y) hz)
            (differentiableAt_of_mem hU (contDiffOn_dir hU hg y') hz)]
        rfl)
      (fun a x y => by
        show spaceD (dir (a • y) g) _ x = _
        rw [show dir (a • y) g = a • dir y g from funext fun q => by simp [dir],
          spaceD_smul a (differentiableAt_of_mem hU (contDiffOn_dir hU hg y) hz)]
        rfl)
  have hB : ∀ x y, B x y = spaceD (dir y g) (t₀, y₀) x := fun _ _ => rfl
  have : Invertible (2 : ℝ) := invertibleTwo
  obtain ⟨b₁, hb₁⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    ⟨fun x y => by simp only [hB]; exact spaceD_dir_comm hU hg hz _ _⟩
  set b := b₁.reindex (finCongr finrank_euclideanSpace_fin)
  have hbo : ∀ i j, i ≠ j → B (b i) (b j) = 0 := fun i j h => by
    simpa [b] using hb₁ ((finCongr finrank_euclideanSpace_fin).symm.injective.ne h)
  obtain ⟨⟨v, hv⟩, hnb⟩ := hb
  have hcrit : spaceD g (t₀, y₀) = 0 := hv.2.1
  have hker : ∀ i, B (b i) (b i) = 0 → IsDegenerateJet g (t₀, y₀) (b i) := fun i hi =>
    ⟨b.ne_zero i, hcrit, ContinuousLinearMap.coe_injective (b.ext fun j => by
      show B (b j) (b i) = 0
      rcases eq_or_ne j i with rfl | h
      exacts [hi, hbo j i h])⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, B (b i) (b i) = 0 := by
    by_contra! h
    refine hv.1 (b.ext_elem fun i => ?_)
    have h0 : B (b i) v = 0 := by rw [hB, hv.2.2]; rfl
    rw [← b.sum_repr v, map_sum, Finset.sum_eq_single i (fun j _ hj => by
      simp [hbo i j hj.symm]) (by simp)] at h0
    simpa [h i] using h0
  set b' := b.reindex (Equiv.swap 0 i₀)
  have hb'0 : b' 0 = b i₀ := by simp [b']
  have hbo' : ∀ i j, i ≠ j → B (b' i) (b' j) = 0 := fun i j h => by
    simpa [b'] using hbo _ _ ((Equiv.swap 0 i₀).injective.ne h)
  have hne : ∀ i, i ≠ 0 → B (b' i) (b' i) ≠ 0 := fun i hi h0 => by
    have hd : ∀ j, B (b' j) (b' j) = 0 → IsDegenerateJet g (t₀, y₀) (b' j) := fun j hj => by
      simpa [b'] using hker (Equiv.swap 0 i₀ j) (by simpa [b'] using hj)
    obtain ⟨a, ha⟩ := IsBirthJet.eq_smul hU hg hz ⟨⟨v, hv⟩, hnb⟩ (hd 0 (by rw [hb'0, hi₀]))
      (hd i h0)
    have := congrArg (fun x => b'.repr x i) ha
    simp [hi.symm] at this
  have hk : IsDegenerateJet g (t₀, y₀) (b' 0) := hb'0 ▸ hker i₀ hi₀
  set d₃ := dir (b' 0) (dir (b' 0) (dir (b' 0) g)) (t₀, y₀)
  set d₁ := timeD (dir (b' 0) g) (t₀, y₀)
  have hd₃ : d₃ ≠ 0 := fun h => hnb ⟨_, hk, .inl h⟩
  have hd₁ : d₁ ≠ 0 := fun h => hnb ⟨_, hk, .inr h⟩
  set ε : ℝ := if 0 < d₃ then 1 else -1
  set β := |d₃|
  have hβ : 0 < β := abs_pos.2 hd₃
  have hε : ε ≠ 0 ∧ ε ^ 3 * d₃ = β := by
    rcases lt_or_gt_of_ne hd₃ with h | h
    · simp [ε, β, h.not_gt, abs_of_neg h]; norm_num
    · simp [ε, β, h, abs_of_pos h]
  set q := fun i => B (b' i) (b' i)
  set w : Fin 3 → ℝ := fun i => if i = 0 then ε else Real.sqrt (β / |q i|)
  have hw : ∀ i, w i ≠ 0 := fun i => by
    by_cases hi : i = 0
    · simp [w, hi, hε.1]
    · simp only [w, if_neg hi]
      exact (Real.sqrt_pos.2 (div_pos hβ (abs_pos.2 (hne i hi)))).ne'
  set b'' := b'.isUnitSMul fun i => (hw i).isUnit
  set L : Space ≃L[ℝ] Space :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans b''.equivFun.symm).toContinuousLinearEquiv
  have hL : ∀ i, L (EuclideanSpace.single i 1) = w i • b' i := fun i => by
    simp [L, b'', Basis.equivFun_symm_apply, Pi.single_apply, Basis.isUnitSMul_apply]
  set κ := β / (2 * (ε * d₁))
  refine ⟨q 1 / |q 1|, q 2 / |q 2|, 2 / β, κ, L, ?_, ?_, by positivity,
    div_ne_zero hβ.ne' (mul_ne_zero two_ne_zero (mul_ne_zero hε.1 hd₁)), ?_⟩
  iterate 2
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 (hne _ (by decide)))]
  set G : ℝ × Space → ℝ := fun p => 2 / β * g (t₀ + κ * p.1, y₀ + L p.2)
  set A : ℝ × Space → ℝ × Space := fun p => (t₀ + κ * p.1, y₀ + L p.2)
  have hAc : Continuous A := by fun_prop
  have hA0 : A (0, 0) = (t₀, y₀) := by simp [A]
  have hA : IsOpen (A ⁻¹' U) := hU.preimage hAc
  have h0 : A (0, 0) ∈ U := hA0 ▸ hz
  have hd : ∀ v, ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Space)),
      dir v G p = 2 / β * dir (L v) g (A p) := fun v =>
    eventually_of_mem (hA.mem_nhds h0) fun p hp =>
      (dir_comp_affine hU hg _ t₀ κ y₀ (L : Space →L[ℝ] Space) v hp).1
  have hdd : ∀ v u, ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : Space)),
      dir u (dir v G) p = 2 / β * dir (L u) (dir (L v) g) (A p) := fun v u => by
    filter_upwards [(hd v).eventually_nhds, hA.mem_nhds h0] with p hp hpU
    rw [(eventuallyEq_dir hp u).self_of_nhds]
    exact (dir_comp_affine hU (contDiffOn_dir hU hg _) _ t₀ κ y₀ (L : Space →L[ℝ] Space) u hpU).1
  refine ⟨hT.preimage (by fun_prop), by simpa using hy, ?_, ?_, fun i j => ?_, ?_, ?_⟩
  · refine contDiffOn_const.mul (hg.comp (ContDiff.contDiffOn ?_) fun p hp => ⟨trivial, hp.2⟩)
    fun_prop
  · ext v
    have := (hd v).self_of_nhds
    simp only [dir, hA0, hcrit, zero_apply, mul_zero] at this
    simpa using this
  · show dir (EuclideanSpace.single i 1) (dir (EuclideanSpace.single j 1) G) (0, 0) = _
    rw [(hdd _ _).self_of_nhds, hA0, hL, hL]
    have : dir (w i • b' i) (dir (w j • b' j) g) (t₀, y₀) = w i * w j * B (b' i) (b' j) := by
      show spaceD (dir (w j • b' j) g) (t₀, y₀) (w i • b' i) = _
      rw [show dir (w j • b' j) g = w j • dir (b' j) g from funext fun p => by simp [dir],
        spaceD_smul _ (differentiableAt_of_mem hU (contDiffOn_dir hU hg _) hz), hB]
      simp
      ring
    rw [this]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl]
      by_cases hi : i = 0
      · subst hi
        simp [hb'0, hi₀]
      · have hq : q i ≠ 0 := hne i hi
        have e : w i * w i = β / |q i| := by
          simp only [w, if_neg hi]
          exact Real.mul_self_sqrt (by positivity)
        rw [e, show B (b' i) (b' i) = q i from rfl]
        have : 2 / β * (β / |q i| * q i) = 2 * (q i / |q i|) := by field_simp
        rw [this]
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
    · rw [if_neg hij, hbo' i j hij, mul_zero, mul_zero]
  · have : dir (EuclideanSpace.single 0 1) (dir (EuclideanSpace.single 0 1)
        (dir (EuclideanSpace.single 0 1) G)) (0, 0) = 2 / β * dir (L (EuclideanSpace.single 0 1))
          (dir (L (EuclideanSpace.single 0 1)) (dir (L (EuclideanSpace.single 0 1)) g))
            (t₀, y₀) := by
      rw [(eventuallyEq_dir (hdd _ _) _).self_of_nhds, ← hA0]
      exact (dir_comp_affine hU (contDiffOn_dir hU (contDiffOn_dir hU hg _) _) _ t₀ κ y₀
        (L : Space →L[ℝ] Space) _ h0).1
    rw [this, hL, show w 0 = ε from if_pos rfl, dir_dir_dir_smul hU hg hz, hε.2]
    field_simp
  · rw [timeD_congr (hd _)]
    refine ((dir_comp_affine hU (contDiffOn_dir hU hg (L (EuclideanSpace.single 0 1))) (2 / β) t₀ κ
      y₀ (L : Space →L[ℝ] Space) 0 h0).2).trans ?_
    show 2 / β * κ * timeD _ (A (0, 0)) = 1
    rw [
      hL, show w 0 = ε from if_pos rfl, show A (0, 0) = _ from hA0]
    have : timeD (dir (ε • b' 0) g) (t₀, y₀) = ε * d₁ := by
      rw [show dir (ε • b' 0) g = ε • dir (b' 0) g from funext fun p => by simp [dir], timeD,
        fderiv_const_smul (differentiableAt_of_mem hU (contDiffOn_dir hU hg _) hz)]
      rfl
    simp only [this, κ]
    have := hε.1
    field_simp

end Canon
