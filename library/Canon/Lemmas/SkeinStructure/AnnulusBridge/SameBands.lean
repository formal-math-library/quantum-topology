/-
Two families of bands with one underlying set and one direction have one class.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.BandClass
import Canon.Lemmas.Skein.SameBands.EdgeReparam
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree

/-!
# Parametrisations of the same bands

If two families of bands cover the same set, the lower edge of each band of the first is an edge
of a band of the second.  When the directions agree, the framed points along these edges are the
same, so the classes agree.  The directions are compared by the degrees of the centre lines over
a circle.

## Main results

* `SkeinStructure.BandBridge.hasDegree_edge`: an edge has the degree of the centre line.
* `SkeinStructure.BandBridge.bandClass_eq_of_bandSet_eq`: equal classes.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {F : Set ℂ} {b : Fin n → ℝ × ℝ → R3}

/-- A path on the closed strip which advances by a period gives a periodic path of the degree of
the centre line, up to the direction. -/
theorem hasDegree_edge (hb : IsBandFamily (𝓡 3) b) {Θ : R3 → Circle}
    (hΘ : ContinuousOn Θ (bandSet b)) (i : Fin n) {f : ℝ → ℝ} (hf : Continuous f) {κ t : ℝ}
    (hκ : κ = 1 ∨ κ = -1) (hf1 : ∀ s, f (s + 1) = f s + 1) (ht : |t| ≤ 1) {k l : ℤ}
    (hk : HasDegree (fun s => Θ (b i (κ * f s, t))) k)
    (hl : HasDegree (fun s => Θ (b i (s, 0))) l) : (k : ℝ) = κ * l := by
  set G : ℝ × ℝ → Circle := fun p => Θ (b i
    (κ * ((1 - p.1) * p.2 + p.1 * f p.2), (Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) * t)) with hG
  have hc : Continuous G := by
    refine hΘ.comp_continuous ((hb.1 i).continuous.comp (Continuous.prodMk ?_ ?_)) fun p =>
      ⟨i, _, _, ?_, rfl⟩
    · exact continuous_const.mul (((continuous_const.sub continuous_fst).mul continuous_snd).add
        (continuous_fst.mul (hf.comp continuous_snd)))
    · exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).mul
        continuous_const
    · obtain ⟨h0, h1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one p.1).2
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_mul h1 ht (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hper : ∀ u s, G (u, s + 1) = G (u, s) := by
    intro u s
    simp only [hG]
    congr 1
    have hp : Periodic (fun x => b i (x, (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) * t)) 1 :=
      fun x => hb.2.1 i x _
    rw [show κ * ((1 - u) * (s + 1) + u * f (s + 1)) =
      κ * ((1 - u) * s + u * f s) + κ by rw [hf1]; ring]
    rcases hκ with h | h <;> rw [h]
    · exact hp _
    · simpa using hp.int_mul (-1) _
  have h1 : HasDegree (fun s => G (1, s)) k := by
    simpa [hG, Set.projIcc_of_right_le] using hk
  rcases hκ with rfl | rfl
  · have h0 : HasDegree (fun s => G (0, s)) l := by
      simpa [hG, Set.projIcc_of_le_left] using hl
    simp [HasDegree.of_family hc hper h0 h1]
  · have h0 : HasDegree (fun s => G (0, s)) (-l) := by
      simpa [hG, Set.projIcc_of_le_left] using hl.neg
    simp [← HasDegree.of_family hc hper h0 h1]

/-- Two families of bands with one set whose directions agree, seen by the degrees over a
circle, have one class. -/
theorem bandClass_eq_of_bandSet_eq {b' : Fin m → ℝ × ℝ → R3} (h : IsBandsIn F b)
    (h' : IsBandsIn F b') (hset : bandSet b = bandSet b')
    (hdir : ∀ i, ∃ Θ : R3 → Circle, ContinuousOn Θ (bandSet b) ∧
      (∀ k, HasDegree (fun s => Θ (b i (s, 0))) k → 0 < k) ∧
      ∀ j k, HasDegree (fun s => Θ (b' j (s, 0))) k → 0 ≤ k) :
    bandClass F b h = bandClass F b' h' := by
  obtain ⟨σ, hσ⟩ := h.1.exists_edge_eq h'.1 hset
  choose κ e φ a c d hκ he hφ hφ1 ha hd hed using hσ
  have hone : ∀ i, κ i = 1 := by
    intro i
    refine (hκ i).resolve_right fun hneg => ?_
    obtain ⟨Θ, hΘ, hpos, hnon⟩ := hdir i
    have hc : ∀ (t : ℝ), |t| ≤ 1 → Continuous fun s => Θ (b i (s, t)) := fun t ht =>
      hΘ.comp_continuous ((h.1.1 i).continuous.comp (Continuous.prodMk_left t))
        fun s => ⟨i, s, t, ht, rfl⟩
    obtain ⟨k, hk⟩ := exists_hasDegree (hc 0 abs_zero_le_one) fun s => by rw [h.1.2.1]
    obtain ⟨k', hk'⟩ := exists_hasDegree (hc (-1) (by simp)) fun s => by rw [h.1.2.1]
    obtain ⟨l, hl⟩ := exists_hasDegree (γ := fun s => Θ (b' (σ i) (s, 0)))
      ((hset ▸ hΘ).comp_continuous ((h'.1.1 _).continuous.comp (Continuous.prodMk_left 0))
        fun s => ⟨σ i, s, 0, abs_zero_le_one, rfl⟩) fun s => by rw [h'.1.2.1]
    have e1 : (k' : ℝ) = k := by
      simpa using hasDegree_edge h.1 hΘ i continuous_id (Or.inl rfl) (fun s => rfl)
        (t := -1) (by simp) (by simpa using hk') hk
    have e2 : (k' : ℝ) = κ i * l :=
      hasDegree_edge h'.1 (hset ▸ hΘ) (σ i) (hφ i) (hκ i) (hφ1 i) (t := -e i)
        (by rcases he i with h0 | h0 <;> simp [h0])
        (by simpa only [fun s => (hed i s).1] using hk') hl
    rw [hneg, e1] at e2
    have hkl : k = -l := by exact_mod_cast (show (k : ℝ) = -l by linarith)
    linarith [hpos k hk, hnon _ l hl]
  have habs : ∀ i, |e i| = 1 := fun i => by rcases he i with h0 | h0 <;> simp [h0]
  set b₁ : Fin n → ℝ × ℝ → R3 := fun i => b' (σ i) with hb₁
  have h₁ : IsBandsIn F b₁ :=
    ⟨h'.1.reindex σ.injective, by rw [hb₁, bandSet_reindex b' σ]; exact h'.2⟩
  set b₂ : Fin n → ℝ × ℝ → R3 := fun i p => b₁ i (p.1, e i * p.2) with hb₂
  have h₂ : IsBandsIn F b₂ := by
    refine ⟨h₁.1.comp_sign he, ?_⟩
    rintro x ⟨i, s, t, ht, rfl⟩
    exact h₁.2 ⟨i, s, e i * t, by rw [abs_mul, habs, one_mul]; exact ht, rfl⟩
  have hm1 : |(-1 : ℝ)| ≤ 1 := by simp
  rw [← bandClass_reindex h₁ h' σ fun i => rfl, ← bandClass_comp_sign h₁ habs h₂,
    bandClass_eq_level h hm1, bandClass_eq_level h₂ hm1]
  refine curveClass_eq_of_points (iUnion_congr fun i => ?_)
  have hpt : ∀ t, level b (-1) i t = level b₂ (-1) i (φ i t) := fun t => by
    show b i (t, -1) = b' (σ i) (φ i t, e i * -1)
    rw [(hed i t).1, hone i, one_mul, mul_neg_one]
  have hs₂ : ∀ s, side b₂ (-1) i s = fderiv ℝ (b' (σ i)) (s, -e i) (0, e i) := fun s => by
    have hA : HasFDerivAt (fun p : ℝ × ℝ => (p.1, e i * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e i • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, -1) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (e i))
    have h2 := ((h₁.contDiff i).differentiable (by simp)
      ((fun p : ℝ × ℝ => (p.1, e i * p.2)) (s, -1))).hasFDerivAt.comp (s, -1) hA
    show fderiv ℝ ((b₁ i) ∘ fun p : ℝ × ℝ => (p.1, e i * p.2)) (s, -1) (0, 1) = _
    rw [h2.fderiv]
    simp [hb₁]
  have hl₂ : ∀ s, deriv (level b₂ (-1) i) s = fderiv ℝ (b' (σ i)) (s, -e i) (1, 0) := fun s => by
    have : level b₂ (-1) i = level b₁ (-e i) i := by
      funext x
      simp [level, hb₂]
    rw [this, h₁.deriv_level]
  have hD : ∀ t, deriv (level b (-1) i) t = a i t • deriv (level b₂ (-1) i) (φ i t) := fun t => by
    have h2 := (hed i t).2.1
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hone i, one_mul] at h2
    rw [h.deriv_level, hl₂]
    exact h2
  have hS : ∀ t, side b (-1) i t =
      c i t • deriv (level b₂ (-1) i) (φ i t) + d i t • side b₂ (-1) i (φ i t) := fun t => by
    have h3 := (hed i t).2.2
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, hone i, one_mul] at h3
    rw [hl₂, hs₂]
    exact h3
  ext q
  constructor
  · rintro ⟨t, -, x, y, w, hx, hy, rfl⟩
    refine ⟨φ i t, mem_univ _, x * a i t, y * d i t, y * c i t + w * a i t, mul_pos hx (ha i t),
      mul_pos hy (hd i t), ?_⟩
    refine Prod.ext (hpt t) (Prod.ext ?_ ?_)
    · simp only [hD, smul_smul]
    · simp only [hD, hS]
      module
  · rintro ⟨s, -, x, y, w, hx, hy, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, φ i t = s := by
      have hp : Periodic (fun x => φ i x - x) 1 := fun x => by
        simp only [hφ1]; ring
      have hint : ∀ r : ℤ, φ i r = φ i 0 + r := fun r => by
        have := hp.int_mul r 0
        simp only [zero_add, mul_one] at this
        linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc
        (show ((⌊s - φ i 0⌋ : ℤ) : ℝ) ≤ ((⌊s - φ i 0⌋ + 1 : ℤ) : ℝ) by push_cast; linarith)
        (hφ i).continuousOn (show s ∈ Icc _ _ from by
          rw [hint, hint]
          push_cast
          constructor <;> linarith [Int.floor_le (s - φ i 0), Int.lt_floor_add_one (s - φ i 0)])
      exact ⟨t, ht⟩
    refine ⟨t, mem_univ _, x / a i t, y / d i t, (w - y / d i t * c i t) / a i t,
      div_pos hx (ha i t), div_pos hy (hd i t), ?_⟩
    have ha' := (ha i t).ne'
    have hd' := (hd i t).ne'
    refine Prod.ext (hpt t).symm (Prod.ext ?_ ?_)
    · simp only [hD, smul_smul, div_mul_cancel₀ _ ha']
    · simp only [hD, hS]
      match_scalars <;> field_simp
      ring

end SkeinStructure.BandBridge
