import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A collar of a torus that follows a disc at its rim

Let a bicollared torus meet a thick disc in a band about the rim of the disc. The bicollar is
changed so that over a narrower band it runs along the disc: over the band the radial lines of the
disc are followed first, and what is left of the old bicollar is pushed off them by a
homeomorphism supported near the band.

## Main results

* `Canon.exists_collar_of_band`
-/

noncomputable section

open Set Metric Topology Function Real

namespace Canon

namespace CompanionTorus

/-- The shift of the interval `[-η, η]` by `κ`, tapered to nothing at the ends. -/
def taper (η κ t : ℝ) : ℝ := t + κ * max 0 (1 - |t| / η)

theorem taper_strictMono {η κ : ℝ} (hη : 0 < η) (hκ : |κ| < η) : StrictMono (taper η κ) := by
  intro t t' h
  have hlip : |max 0 (1 - |t'| / η) - max 0 (1 - |t| / η)| ≤ (t' - t) / η := by
    rw [max_comm 0 (1 - |t'| / η), max_comm 0 (1 - |t| / η)]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [show 1 - |t'| / η - (1 - |t| / η) = (|t| - |t'|) / η by ring, abs_div, abs_of_pos hη]
    gcongr
    exact (abs_abs_sub_abs_le_abs_sub t t').trans_eq (by rw [abs_of_nonpos] <;> linarith)
  have h1 : |κ| * ((t' - t) / η) < t' - t := by
    rw [← mul_div_assoc, div_lt_iff₀ hη]
    nlinarith [mul_lt_mul_of_pos_right hκ (sub_pos.2 h)]
  have h2 := (mul_le_mul_of_nonneg_left hlip (abs_nonneg κ)).trans_lt h1
  rw [← abs_mul, abs_lt] at h2
  simp only [taper]
  linarith [h2.1]

theorem taper_of_le {η t : ℝ} (κ : ℝ) (hη : 0 < η) (h : η ≤ |t|) : taper η κ t = t := by
  rw [taper, max_eq_left (sub_nonpos.2 ((one_le_div hη).2 h)), mul_zero, add_zero]

theorem abs_taper_le {η κ t : ℝ} (hη : 0 < η) (hκ : |κ| < η) (ht : |t| ≤ η) :
    |taper η κ t| ≤ η := by
  have h := (taper_strictMono hη hκ).monotone
  rw [abs_le] at ht ⊢
  exact ⟨(taper_of_le κ hη (by simp [abs_of_pos hη])).symm.trans_le (h ht.1),
    (h ht.2).trans_eq (taper_of_le κ hη (by simp [abs_of_pos hη]))⟩

theorem exists_taper_eq {η κ t : ℝ} (hη : 0 < η) (ht : |t| ≤ η) :
    ∃ u, |u| ≤ η ∧ taper η κ u = t := by
  rw [abs_le] at ht
  obtain ⟨u, hu, hue⟩ : t ∈ taper η κ '' Icc (-η) η := by
    refine intermediate_value_Icc (by linarith) (by unfold taper; fun_prop) ?_
    rwa [taper_of_le κ hη (by simp [abs_of_pos hη]), taper_of_le κ hη (by simp [abs_of_pos hη])]
  exact ⟨u, abs_le.2 ⟨hu.1, hu.2⟩, hue⟩

/-- A homeomorphism of the cylinder `ℂ × ℝ` that moves the unit circle at height `s` radially by
`-γ s` and is the identity off the annulus of half width `η` about it. -/
theorem exists_radialShift {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (hγη : ∀ s, |γ s| < η) :
    ∃ r : ℂ × ℝ ≃ₜ ℂ × ℝ, (∀ p, η ≤ |‖p.1‖ - 1| ∨ γ p.2 = 0 → r p = p) ∧
      ∀ (z : Circle) (s t : ℝ), |t| ≤ η →
        r ((1 - t) • (z : ℂ), s) = ((1 - taper η (γ s) t) • (z : ℂ), s) := by
  classical
  let φ : ℝ → ℝ → ℝ := fun s ρ => 1 - taper η (γ s) (1 - ρ)
  have hφm : ∀ s, StrictMono (φ s) := fun s ρ ρ' h => by
    have := taper_strictMono hη (hγη s) (sub_lt_sub_left h 1)
    simp only [φ]; linarith
  have hφout : ∀ s ρ, η ≤ |ρ - 1| → φ s ρ = ρ := fun s ρ h => by
    simp only [φ, taper_of_le _ hη (by rwa [abs_sub_comm])]; ring
  let f : ℂ × ℝ → ℂ × ℝ := fun p =>
    ((1 - γ p.2 * max 0 (1 - |1 - ‖p.1‖| / η) / max ‖p.1‖ (1 - η)) • p.1, p.2)
  have hden : ∀ ρ : ℝ, max ρ (1 - η) ≠ 0 := fun ρ =>
    (lt_of_lt_of_le (by linarith) (le_max_right ρ (1 - η))).ne'
  have hfc : Continuous f := by
    refine Continuous.prodMk (Continuous.smul (continuous_const.sub (Continuous.div ?_ ?_
      fun p => hden _)) continuous_fst) continuous_snd <;> fun_prop
  have hfid : ∀ p, η ≤ |‖p.1‖ - 1| ∨ γ p.2 = 0 → f p = p := fun p h => by
    rcases h with h | h
    · have : max 0 (1 - |1 - ‖p.1‖| / η) = 0 :=
        max_eq_left (sub_nonpos.2 ((one_le_div hη).2 (by rwa [abs_sub_comm])))
      simp [f, this]
    · simp [f, h]
  -- along each ray the map is `φ`
  have hray : ∀ (u : ℂ) (s ρ : ℝ), ‖u‖ = 1 → 0 ≤ ρ → f (ρ • u, s) = (φ s ρ • u, s) := by
    intro u s ρ hu hρ
    have hn : ‖ρ • u‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ, hu, mul_one]
    rcases le_or_gt η |ρ - 1| with h | h
    · rw [hfid (ρ • u, s) (Or.inl (by rw [hn]; exact h)), hφout s ρ h]
    · rw [abs_lt] at h
      have hm : max ρ (1 - η) = ρ := max_eq_left (by linarith [h.1])
      simp only [f, φ, taper, hn, hm, smul_smul]
      congr 2
      field_simp [show ρ ≠ 0 from ne_of_gt (by linarith [h.1])]
      ring
  have hpol : ∀ w : ℂ, ∃ u : ℂ, ‖u‖ = 1 ∧ w = ‖w‖ • u := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw, (smul_inv_smul₀ (norm_ne_zero_iff.2 hw) w).symm⟩
  have hφ0 : ∀ s, φ s 0 = 0 := fun s => hφout s 0 (by simpa using hη1.le)
  have hφnn : ∀ s ρ, 0 ≤ ρ → 0 ≤ φ s ρ := fun s ρ hρ => hφ0 s ▸ (hφm s).monotone hρ
  have hbij : Bijective f := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨w, s⟩ := p
      obtain ⟨w', s'⟩ := q
      obtain rfl : s = s' := congrArg Prod.snd h
      obtain ⟨u, hu, hw⟩ := hpol w
      obtain ⟨u', hu', hw'⟩ := hpol w'
      rw [hw, hw', hray u s _ hu (norm_nonneg w), hray u' s _ hu' (norm_nonneg w')] at h
      have h1 : φ s ‖w‖ • u = φ s ‖w'‖ • u' := congrArg Prod.fst h
      have hn := congrArg norm h1
      rw [norm_smul, norm_smul, hu, hu', mul_one, mul_one,
        Real.norm_of_nonneg (hφnn s _ (norm_nonneg w)),
        Real.norm_of_nonneg (hφnn s _ (norm_nonneg w'))] at hn
      rcases eq_or_ne ‖w‖ 0 with h0 | h0
      · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (((hφm s).injective hn).symm.trans h0)]
      · have hne : φ s ‖w'‖ ≠ 0 := fun h' =>
          h0 ((hφm s).injective (hn.trans (h'.trans (hφ0 s).symm)))
        rw [hn] at h1
        rw [hw, hw', (hφm s).injective hn, smul_right_injective ℂ hne h1]
    · obtain ⟨u, hu, hw⟩ := hpol p.1
      obtain ⟨ρ, hρ, hρe⟩ : ‖p.1‖ ∈ φ p.2 '' Icc 0 (‖p.1‖ + 2) := by
        refine intermediate_value_Icc (by positivity) (by simp only [φ, taper]; fun_prop) ?_
        rw [hφ0, hφout p.2 _ (by rw [abs_of_nonneg] <;> linarith [norm_nonneg p.1])]
        exact ⟨norm_nonneg _, by linarith⟩
      exact ⟨(ρ • u, p.2), by rw [hray u p.2 ρ hu hρ.1, hρe, ← hw]⟩
  refine ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hfc fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hfc.continuousOn hbij.1.injOn, hfid, fun z s t ht => ?_⟩
  show f _ = _
  rw [abs_le] at ht
  rw [hray z s (1 - t) (Circle.norm_coe z) (by linarith)]
  simp [φ]

/-- The distance from `1` along the circle is the absolute value of the argument. -/
theorem arccos_re_coe (z : Circle) : Real.arccos (z : ℂ).re = |Complex.arg z| := by
  conv_lhs => rw [← Circle.exp_arg z]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

/-- The distance from `1` along the circle of `exp (i s)`, for `|s| ≤ π`. -/
theorem arccos_re_exp {s : ℝ} (hs : |s| ≤ π) :
    Real.arccos ((Circle.exp s : Circle) : ℂ).re = |s| := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) hs]

/-- Within a right angle of `1` the argument is continuous. -/
theorem continuousAt_arg_coe {z : Circle} (hz : |Complex.arg z| < π / 2) :
    ContinuousAt (fun u : Circle => Complex.arg u) z := by
  refine ContinuousAt.comp (f := fun u : Circle => (u : ℂ))
    (Complex.continuousAt_arg (Or.inl ?_)) (by fun_prop)
  rw [← Circle.exp_arg z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.1 hz)

end CompanionTorus

open CompanionTorus

variable {X : Type*} [TopologicalSpace X] [T2Space X] {e : Torus × ℝ → X} {d : ℂ × ℝ → X}

omit [T2Space X] in
/-- The two sides of the rim of a thick disc are on the two sides of the torus: after a possible
reversal of the bicollar, its height has the sign of the distance inwards from the rim. -/
theorem exists_bicollar_sign (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {a : ℝ} (ha : 0 < a)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e ((Circle.exp s, z), 0)) :
    ∃ e' : Torus × ℝ → X, IsOpenEmbedding e' ∧ (∀ x, e' (x, 0) = e (x, 0)) ∧
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (z : Circle) (s t : ℝ), |s| ≤ a → |t| ≤ η →
        ∃ q r, e' (q, r) = d ((1 - t) • (z : ℂ), s) ∧ (t ≠ 0 → 0 < t * r) := by
  classical
  -- a closed annulus about the rim inside the bicollar
  have hK : IsCompact (sphere (0 : ℂ) 1 ×ˢ Icc (-a) a) := (isCompact_sphere _ _).prod isCompact_Icc
  have hKU : sphere (0 : ℂ) 1 ×ˢ Icc (-a) a ⊆ d ⁻¹' range e := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    exact ⟨_, (hband ⟨w, hw⟩ s (abs_le.2 hs)).symm⟩
  obtain ⟨δ, hδ, hδU⟩ :=
    hK.exists_cthickening_subset_open (he.isOpen_range.preimage hd.continuous) hKU
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η < 1 :=
    ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let P : Circle × ℝ × ℝ → ℂ × ℝ := fun q => ((1 - q.2.2) • (q.1 : ℂ), q.2.1)
  let B : Set (Circle × ℝ × ℝ) := univ ×ˢ Icc (-a) a ×ˢ Icc (-η) η
  have hPB : ∀ q ∈ B, d (P q) ∈ range e := fun q hq => hδU (mem_cthickening_of_dist_le _
    ((q.1 : ℂ), q.2.1) δ _ ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), hq.2.1⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
        show (P q).1 - (q.1 : ℂ) = -(q.2.2 • (q.1 : ℂ)) by
          show (1 - q.2.2) • (q.1 : ℂ) - q.1 = _
          rw [sub_smul, one_smul, sub_sub_cancel_left],
        norm_neg, norm_smul, Circle.norm_coe, mul_one]
      exact (abs_le.2 hq.2.2).trans hηδ))
  have : Nonempty (Torus × ℝ) := ⟨((1, 1), 0)⟩
  let h : Circle × ℝ × ℝ → ℝ := fun q => ((he.toOpenPartialHomeomorph e).symm (d (P q))).2
  have hh : ContinuousOn h B := continuous_snd.comp_continuousOn
    ((he.toOpenPartialHomeomorph e).continuousOn_symm.comp
      (hd.continuous.comp (by fun_prop)).continuousOn fun q hq => by simpa using hPB q hq)
  have hval : ∀ q ∈ B, ∃ x, e (x, h q) = d (P q) := fun q hq => by
    obtain ⟨⟨x, r⟩, hx⟩ := hPB q hq
    exact ⟨x, by simp only [h, ← hx]; rw [he.toOpenPartialHomeomorph_left_inv]⟩
  have hne : ∀ q ∈ B, q.2.2 ≠ 0 → h q ≠ 0 := fun q hq ht h0 => by
    obtain ⟨x, hx⟩ := hval q hq
    have hP : ‖(P q).1‖ = 1 := (hmeet _).1 ⟨x, by rw [← hx, h0]⟩
    have h2 := hq.2.2
    simp only [P, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs] at hP
    rw [abs_of_pos (by linarith [h2.2])] at hP
    exact ht (by linarith)
  -- the sign is constant on either half
  have hpc : ∀ I : Set ℝ, IsPreconnected I → IsPreconnected
      ((univ : Set Circle) ×ˢ Icc (-a) a ×ˢ I) := fun I hI => by
    exact isPreconnected_univ.prod (isPreconnected_Icc.prod hI)
  have hsub : ∀ I : Set ℝ, I ⊆ Icc (-η) η → (univ : Set Circle) ×ˢ Icc (-a) a ×ˢ I ⊆ B :=
    fun I hI => prod_mono subset_rfl (prod_mono subset_rfl hI)
  have hsign : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc (-η) η → (∀ t ∈ I, t ≠ 0) →
      (∀ q ∈ (univ : Set Circle) ×ˢ Icc (-a) a ×ˢ I, 0 < h q) ∨
        ∀ q ∈ (univ : Set Circle) ×ˢ Icc (-a) a ×ˢ I, h q < 0 := by
    intro I hI hIs hI0
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨q, hq, hq0⟩, q', hq', hq'0⟩ := hcon
    obtain ⟨q'', hq'', h''⟩ :=
      (hpc I hI).intermediate_value hq hq' (hh.mono (hsub I hIs)) ⟨hq0, hq'0⟩
    exact hne q'' (hsub I hIs hq'') (hI0 _ hq''.2.2) h''
  -- the disc meets both sides of the torus at its rim
  let W : Set (ℂ × ℝ) := {p | |‖p.1‖ - 1| < η ∧ |p.2| < a}
  have hW : IsOpen W :=
    (isOpen_lt (f := fun p : ℂ × ℝ => |‖p.1‖ - 1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)
  have hx0 : e (((1 : Circle), (1 : Circle)), 0) ∈ d '' W :=
    ⟨(((1 : Circle) : ℂ), 0), by simp [W, hη, ha], by
      rw [hband 1 0 (by simpa using ha.le), Circle.exp_zero]⟩
  have hboth : ∀ κ : ℝ, κ = 1 ∨ κ = -1 →
      ∃ q ∈ B, q.2.2 ≠ 0 ∧ 0 < κ * h q := by
    intro κ hκ
    have hmem : (fun r => e (((1 : Circle), (1 : Circle)), κ * r)) ⁻¹' (d '' W) ∈ 𝓝 (0 : ℝ) :=
      ((hd.isOpenMap W hW).preimage (he.continuous.comp (by fun_prop))).mem_nhds
        (by simpa using hx0)
    obtain ⟨r, hr, ⟨w, s⟩, ⟨hw, hs⟩, hwe⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      (mem_nhdsWithin_of_mem_nhds hmem)).exists
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw; linarith
    let z : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩
    refine ⟨(z, s, 1 - ‖w‖), ⟨trivial, abs_le.1 hs.le, ?_⟩, ?_, ?_⟩
    · rw [abs_sub_comm] at hw
      exact abs_le.1 hw.le
    · intro h0
      obtain ⟨x, hx⟩ := (hmeet (w, s)).2 (by simp only at h0 ⊢; linarith)
      rw [hwe] at hx
      have := congrArg Prod.snd (he.injective hx)
      simp only at this
      rcases hκ with rfl | rfl <;> simp at this <;> exact hr.ne' (by linarith)
    · have hPq : P (z, s, 1 - ‖w‖) = (w, s) := Prod.ext
        (by show (1 - (1 - ‖w‖)) • (‖w‖⁻¹ • w) = w
            rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hw0)]) rfl
      simp only [h, hPq, hwe, he.toOpenPartialHomeomorph_left_inv]
      rcases hκ with rfl | rfl <;> simpa using hr
  have hor : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ q ∈ B, q.2.2 ≠ 0 → 0 < q.2.2 * (κ * h q) := by
    have hp : Ioc 0 η ⊆ Icc (-η) η := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hm : Ico (-η) 0 ⊆ Icc (-η) η := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have hsplit : ∀ q ∈ B, q.2.2 ≠ 0 → q ∈ (univ : Set Circle) ×ˢ Icc (-a) a ×ˢ Ioc 0 η ∨
        q ∈ (univ : Set Circle) ×ˢ Icc (-a) a ×ˢ Ico (-η) 0 := fun q hq ht => by
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact Or.inr ⟨trivial, hq.2.1, hq.2.2.1, ht⟩
      · exact Or.inl ⟨trivial, hq.2.1, ht, hq.2.2.2⟩
    obtain ⟨qp, hqp, hqp0, hpp⟩ := hboth 1 (Or.inl rfl)
    obtain ⟨qm, hqm, hqm0, hmm⟩ := hboth (-1) (Or.inr rfl)
    rcases hsign _ isPreconnected_Ioc hp (fun t ht => ht.1.ne') with h1 | h1 <;>
      rcases hsign _ isPreconnected_Ico hm (fun t ht => ht.2.ne) with h2 | h2
    · rcases hsplit qm hqm hqm0 with h' | h'
      · linarith [h1 qm h']
      · linarith [h2 qm h']
    · refine ⟨1, Or.inl rfl, fun q hq ht => ?_⟩
      rcases hsplit q hq ht with h' | h'
      · simpa using mul_pos h'.2.2.1 (h1 q h')
      · simpa using mul_pos_of_neg_of_neg h'.2.2.2 (h2 q h')
    · refine ⟨-1, Or.inr rfl, fun q hq ht => ?_⟩
      rcases hsplit q hq ht with h' | h'
      · simpa using mul_neg_of_pos_of_neg h'.2.2.1 (h1 q h')
      · simpa using mul_neg_of_neg_of_pos h'.2.2.2 (h2 q h')
    · rcases hsplit qp hqp hqp0 with h' | h'
      · linarith [h1 qp h']
      · linarith [h2 qp h']
  obtain ⟨κ, hκ, hκs⟩ := hor
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  refine ⟨fun p => e (p.1, κ * p.2),
    he.comp ((Homeomorph.refl Torus).prodCongr (Homeomorph.mulLeft₀ κ hκ0)).isOpenEmbedding,
    fun x => by simp, η, hη, hη1, fun z s t hs ht => ?_⟩
  have hq : (z, s, t) ∈ B := ⟨trivial, abs_le.1 hs, abs_le.1 ht⟩
  obtain ⟨x, hx⟩ := hval _ hq
  refine ⟨x, κ * h (z, s, t), ?_, hκs _ hq⟩
  show e (x, κ * (κ * h (z, s, t))) = _
  rw [← mul_assoc, hκκ, one_mul, hx]

/-- Over a narrower band a bicollar of a torus can be made to follow the radial lines of a thick
disc that meets the torus in a band. -/
theorem exists_collar_of_band (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e ((Circle.exp s, z), 0)) :
    ∃ e' : Torus × ℝ → X, Continuous e' ∧ Injective e' ∧ (∀ x, e' (x, 0) = e (x, 0)) ∧
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (z : Circle) (s t : ℝ), |s| ≤ a / 2 → |t| < η →
        e' ((Circle.exp s, z), t) = d ((1 - t) • (z : ℂ), s) := by
  classical
  obtain ⟨e₁, he₁, he₁0, η, hη, hη1, hside⟩ := exists_bicollar_sign he hd hmeet ha hband
  -- the height to which the radial lines are followed
  let bump : ℝ → ℝ := fun s => η / 2 * max 0 (min 1 ((a - |s|) / (a / 2)))
  have hbumpc : Continuous bump := by fun_prop
  have hbump0 : ∀ s, 0 ≤ bump s := fun s => mul_nonneg (by linarith) (le_max_left _ _)
  have hbumpη : ∀ s, bump s < η := fun s =>
    lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) (max_le zero_le_one (min_le_left _ _)))
      (by linarith)
  have hbump1 : ∀ s, |s| ≤ a / 2 → bump s = η / 2 := fun s hs => by
    have : 1 ≤ (a - |s|) / (a / 2) := (one_le_div (by linarith)).2 (by linarith)
    simp [bump, min_eq_left this]
  have hbumpa : ∀ s, a ≤ |s| → bump s = 0 := fun s hs => by
    have : (a - |s|) / (a / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [bump, max_eq_left ((min_le_right _ _).trans this)]
  have hshift : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → ∃ H : X ≃ₜ X,
      (∀ y, (∀ z s t, |s| ≤ a → |t| ≤ η → y ≠ d ((1 - t) • ((z : Circle) : ℂ), s)) → H y = y) ∧
      ∀ (z : Circle) (s t : ℝ), |t| ≤ η →
        H (d ((1 - t) • (z : ℂ), s)) = d ((1 - taper η (κ * bump s) t) • (z : ℂ), s) := by
    intro κ hκ
    obtain ⟨r, hr0, hr⟩ := exists_radialShift hη hη1 (hbumpc.const_mul κ) fun s => by
      rcases hκ with rfl | rfl <;> simp [abs_of_nonneg (hbump0 s), hbumpη s]
    let K : Set (ℂ × ℝ) :=
      (fun q : Circle × ℝ × ℝ => ((1 - q.2.2) • (q.1 : ℂ), q.2.1)) ''
        (univ ×ˢ Icc (-a) a ×ˢ Icc (-η) η)
    have hKc : IsCompact K :=
      (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
    obtain ⟨H, hH, hH0⟩ := exists_homeomorph_extend hd r hKc fun p hp => by
      refine hr0 p ((em (η ≤ |‖p.1‖ - 1|)).imp_right fun h => ?_)
      rw [hbumpa, mul_zero]
      by_contra hs
      push Not at h hs
      have hp0 : p.1 ≠ 0 := fun h0 => by simp [h0] at h; linarith
      refine hp ⟨(⟨‖p.1‖⁻¹ • p.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hp0)⟩,
        p.2, 1 - ‖p.1‖), ⟨trivial, abs_le.1 hs.le, abs_le.1 (by rw [abs_sub_comm]; exact h.le)⟩,
        Prod.ext ?_ rfl⟩
      show (1 - (1 - ‖p.1‖)) • (‖p.1‖⁻¹ • p.1) = p.1
      rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hp0)]
    refine ⟨H, fun y hy => hH0 y ?_, fun z s t ht => by rw [hH, hr z s t ht]⟩
    rintro ⟨p, ⟨⟨z, s, t⟩, ⟨-, hs, ht⟩, rfl⟩, rfl⟩
    exact hy z s t (abs_le.2 hs) (abs_le.2 ht) rfl
  choose H hH0 hH using hshift
  -- the first angle, read in `[-π, π]`
  let ang : Torus → ℝ := fun x => Complex.arg x.1
  have hexp : ∀ x : Torus, (Circle.exp (ang x), x.2) = x := fun x => Prod.ext (Circle.exp_arg _) rfl
  let lam : Torus → ℝ := fun x => bump (Real.arccos (x.1 : ℂ).re)
  have hacos : ∀ x : Torus, Real.arccos (x.1 : ℂ).re = |ang x| := fun x => arccos_re_coe x.1
  have hlam : ∀ x, lam x = bump (ang x) := fun x => by simp [lam, bump, hacos x]
  have hlamc : Continuous lam := hbumpc.comp (Real.continuous_arccos.comp (by fun_prop))
  have hang : ∀ (z : Circle) (s : ℝ), |s| ≤ a → ang (Circle.exp s, z) = s := fun z s hs => by
    have := abs_le.1 hs
    exact Circle.arg_exp (by linarith [two_le_pi]) (by linarith [two_le_pi])
  let inner : Torus × ℝ → X := fun q => d ((1 - q.2) • (q.1.2 : ℂ), ang q.1)
  have hinner0 : ∀ x, |ang x| ≤ a → inner (x, 0) = e₁ (x, 0) := fun x hx => by
    simp only [inner, sub_zero, one_smul, he₁0, hband x.2 _ hx, hexp]
  let outer : ℝ → (ℝ → X ≃ₜ X) → Torus × ℝ → X := fun κ G q => G κ (e₁ (q.1, q.2 - κ * lam q.1))
  let Hs : ℝ → X ≃ₜ X := fun κ =>
    if h : κ = 1 ∨ κ = -1 then H κ h else Homeomorph.refl X
  have hHs : ∀ κ (hκ : κ = 1 ∨ κ = -1), Hs κ = H κ hκ := fun κ hκ => dif_pos hκ
  have hsmall : ∀ x r, 0 < lam x → |r| ≤ lam x → |ang x| ≤ a ∧ |r| ≤ η := fun x r hx hr => by
    refine ⟨le_of_not_gt fun h => hx.ne' ?_, hr.trans ?_⟩
    · rw [hlam, hbumpa _ h.le]
    · rw [hlam]; exact (hbumpη _).le
  -- where the torus goes
  have htorus : ∀ κ (hκ : κ = 1 ∨ κ = -1) x, |ang x| ≤ a →
      Hs κ (e₁ (x, 0)) = inner (x, κ * lam x) := fun κ hκ x hx => by
    rw [← hinner0 x hx]
    simp only [inner, hHs κ hκ]
    rw [hH κ hκ x.2 _ 0 (by simpa using hη.le), hlam]
    simp [taper]
  have hfix : ∀ κ (hκ : κ = 1 ∨ κ = -1) x, lam x = 0 → Hs κ (e₁ (x, 0)) = e₁ (x, 0) :=
    fun κ hκ x hx => by
      rcases le_or_gt |ang x| a with h | h
      · rw [htorus κ hκ x h, hx, mul_zero, hinner0 x h]
      rw [hHs κ hκ]
      refine hH0 κ hκ _ fun z s t hs ht hy => ?_
      obtain ⟨q, r, hqr, hsgn⟩ := hside z s t hs ht
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he₁.injective (hy.trans hqr.symm))
      have ht0 : t = 0 := by
        by_contra h0
        simpa using hsgn h0
      rw [ht0, sub_zero, one_smul, hband z s hs, ← he₁0] at hy
      have := congrArg ang (Prod.mk.inj (he₁.injective hy)).1
      rw [hang z s hs] at this
      rw [this] at h
      linarith
  -- the outer part keeps to its side and misses the radial lines
  have hout : ∀ κ (hκ : κ = 1 ∨ κ = -1) (x : Torus) (t : ℝ), lam x ≤ κ * t →
      (t = 0 → Hs κ (e₁ (x, t - κ * lam x)) = e₁ (x, 0)) ∧
      (t ≠ 0 → ∃ q r, 0 < κ * r ∧ Hs κ (e₁ (x, t - κ * lam x)) = e₁ (q, r)) ∧
      ∀ y, |κ * y.2| < lam y.1 → Hs κ (e₁ (x, t - κ * lam x)) ≠ inner y := by
    intro κ hκ x t hxt
    have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    have hl0 : 0 ≤ lam x := hbump0 _
    refine ⟨fun ht => ?_, fun ht => ?_, fun y hy heq => ?_⟩
    · subst ht
      have hx : lam x = 0 := le_antisymm (by simpa using hxt) hl0
      rw [hx, mul_zero, sub_zero, hfix κ hκ x hx]
    · have hr : 0 ≤ κ * (t - κ * lam x) := by
        rw [mul_sub, ← mul_assoc, hκκ, one_mul]; linarith
      rcases hr.eq_or_lt with h | h
      · have ht' : t - κ * lam x = 0 := by
          rcases hκ with rfl | rfl <;> simp at h <;> linarith
        have hxpos : 0 < lam x := hl0.lt_of_ne fun h0 => ht (by rw [← h0] at ht'; simpa using ht')
        obtain ⟨hxa, hxη⟩ := hsmall x (κ * lam x) hxpos (by
          rcases hκ with rfl | rfl <;> simp [abs_of_pos hxpos])
        obtain ⟨q, r, hqr, hsgn⟩ := hside x.2 (ang x) (κ * lam x) hxa hxη
        refine ⟨q, r, ?_, by rw [ht', htorus κ hκ x hxa, hqr]⟩
        have := hsgn (mul_ne_zero (left_ne_zero_of_mul (hκκ.trans_ne one_ne_zero)) hxpos.ne')
        nlinarith
      · by_cases hy : ∃ z s u, |s| ≤ a ∧ |u| ≤ η ∧
            e₁ (x, t - κ * lam x) = d ((1 - u) • ((z : Circle) : ℂ), s)
        · obtain ⟨z, s, u, hs, hu, hy⟩ := hy
          obtain ⟨q, r, hqr, hsgn⟩ := hside z s u hs hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he₁.injective (hy.trans hqr.symm))
          have hu0 : u ≠ 0 := fun h0 => by
            subst h0
            rw [sub_zero, one_smul, hband z s hs, ← he₁0] at hy
            have := (Prod.mk.inj (he₁.injective hy)).2
            rw [this, mul_zero] at h
            exact h.false
          have hκu : 0 < κ * u := by nlinarith [hsgn hu0]
          have hb : |κ * bump s| < η := by
            rcases hκ with rfl | rfl <;> simp [abs_of_nonneg (hbump0 s), hbumpη s]
          obtain ⟨q', r', hqr', hsgn'⟩ :=
            hside z s (taper η (κ * bump s) u) hs (abs_taper_le hη hb hu)
          have hpos : 0 < κ * taper η (κ * bump s) u := by
            rw [taper, mul_add, ← mul_assoc κ, ← mul_assoc κ κ, hκκ, one_mul]
            exact add_pos_of_pos_of_nonneg hκu (mul_nonneg (hbump0 s) (le_max_left _ _))
          refine ⟨q', r', ?_, by rw [hy, hHs κ hκ, hH κ hκ z s u hu, hqr']⟩
          have := hsgn' (fun h0 => by rw [h0, mul_zero] at hpos; exact hpos.false)
          nlinarith
        · push Not at hy
          exact ⟨x, _, h, by rw [hHs κ hκ, hH0 κ hκ _ fun z s u hs hu => hy z s u hs hu]⟩
    · obtain ⟨y, r⟩ := y
      have hκr : |κ * r| = |r| := by rcases hκ with rfl | rfl <;> simp
      rw [hκr] at hy
      have hypos : 0 < lam y := (abs_nonneg r).trans_lt hy
      obtain ⟨hya, hyη⟩ := hsmall y r hypos hy.le
      obtain ⟨u, hu, hur⟩ := exists_taper_eq (κ := κ * bump (ang y)) hη hyη
      have hpre : Hs κ (d ((1 - u) • (y.2 : ℂ), ang y)) = inner (y, r) := by
        rw [hHs κ hκ, hH κ hκ _ _ u hu, hur]
      have h1 := (Hs κ).injective (heq.trans hpre.symm)
      obtain ⟨q, r', hqr, hsgn⟩ := hside y.2 (ang y) u hya hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he₁.injective (h1.trans hqr.symm))
      -- the preimage is on the other side
      have hu0 : κ * u < 0 := by
        by_contra hn
        push Not at hn
        rw [abs_le] at hu
        have hb0 := hbump0 (ang y)
        have hbη := hbumpη (ang y)
        rw [hlam] at hy
        rw [abs_lt] at hy
        rw [← hur, taper] at hy
        have hmx : 1 - |u| / η ≤ max 0 (1 - |u| / η) := le_max_right _ _
        rcases hκ with rfl | rfl
        · rw [one_mul] at hn
          rw [abs_of_nonneg hn] at hmx hy
          have : bump (ang y) * (u / η) ≤ u :=
            calc bump (ang y) * (u / η) ≤ η * (u / η) :=
                  mul_le_mul_of_nonneg_right hbη.le (div_nonneg hn hη.le)
              _ = u := mul_div_cancel₀ u hη.ne'
          nlinarith [mul_le_mul_of_nonneg_left hmx hb0]
        · have hn' : u ≤ 0 := by linarith
          rw [abs_of_nonpos hn'] at hmx hy
          have : bump (ang y) * (-u / η) ≤ -u :=
            calc bump (ang y) * (-u / η) ≤ η * (-u / η) :=
                  mul_le_mul_of_nonneg_right hbη.le (div_nonneg (by linarith) hη.le)
              _ = -u := mul_div_cancel₀ _ hη.ne'
          nlinarith [mul_le_mul_of_nonneg_left hmx hb0]
      have hr' := hsgn (fun h0 => by rw [h0, mul_zero] at hu0; exact hu0.false)
      have hr0 : 0 ≤ κ * (t - κ * lam x) := by
        rw [mul_sub, ← mul_assoc, hκκ, one_mul]; linarith
      nlinarith
  let E : Torus × ℝ → X := fun q =>
    if |q.2| < lam q.1 then inner q else if 0 ≤ q.2 then outer 1 Hs q else outer (-1) Hs q
  have hEin : ∀ q, |q.2| < lam q.1 → E q = inner q := fun q h => if_pos h
  have hEout : ∀ κ, κ = 1 ∨ κ = -1 → ∀ q, lam q.1 ≤ κ * q.2 → E q = outer κ Hs q := by
    intro κ hκ q h
    have hnot : ¬ |q.2| < lam q.1 := not_lt.2 (h.trans (by
      rcases hκ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))
    simp only [E, if_neg hnot]
    rcases hκ with rfl | rfl
    · rw [if_pos (by simpa using (hbump0 _).trans h)]
    · by_cases h0 : 0 ≤ q.2
      · have hq0 : q.2 = 0 := le_antisymm (by linarith [(hbump0 _).trans h]) h0
        have hl : lam q.1 = 0 := le_antisymm (by simpa [hq0] using h) (hbump0 _)
        rw [if_pos h0]
        simp only [outer, hq0, hl, mul_zero, sub_zero,
          hfix 1 (Or.inl rfl) q.1 hl, hfix (-1) (Or.inr rfl) q.1 hl]
      · rw [if_neg h0]
  have hcases : ∀ q : Torus × ℝ, |q.2| < lam q.1 ∨
      ∃ κ, (κ = 1 ∨ κ = -1) ∧ lam q.1 ≤ κ * q.2 := fun q => by
    rcases lt_or_ge |q.2| (lam q.1) with h | h
    · exact Or.inl h
    · rcases le_total 0 q.2 with h0 | h0
      · exact Or.inr ⟨1, Or.inl rfl, by simpa [abs_of_nonneg h0] using h⟩
      · exact Or.inr ⟨-1, Or.inr rfl, by simpa [abs_of_nonpos h0] using h⟩
  have hclass : ∀ q, (q.2 = 0 → E q = e₁ (q.1, 0)) ∧
      (q.2 ≠ 0 → ∃ p r, 0 < q.2 * r ∧ E q = e₁ (p, r)) := by
    rintro ⟨x, t⟩
    rcases hcases (x, t) with h | ⟨κ, hκ, h⟩
    · rw [hEin _ h]
      obtain ⟨hxa, hxt⟩ := hsmall x t ((abs_nonneg t).trans_lt h) h.le
      refine ⟨fun h0 => by simp only at h0; subst h0; exact hinner0 x hxa, fun h0 => ?_⟩
      obtain ⟨p, r, hpr, hs⟩ := hside x.2 (ang x) t hxa hxt
      exact ⟨p, r, hs h0, hpr.symm⟩
    · rw [hEout κ hκ _ h]
      refine ⟨(hout κ hκ x t h).1, fun h0 => ?_⟩
      obtain ⟨p, r, hr, hpr⟩ := (hout κ hκ x t h).2.1 h0
      have hκt : 0 < κ * t := ((hbump0 _).trans h).lt_of_ne (mul_ne_zero
        (by rcases hκ with rfl | rfl <;> norm_num) h0).symm
      refine ⟨p, r, ?_, hpr⟩
      show 0 < t * r
      rcases hκ with rfl | rfl <;> nlinarith [mul_pos hr hκt]
  have hinj : Injective E := by
    rintro ⟨x, t⟩ ⟨y, u⟩ h
    by_cases ht : t = 0
    · rw [(hclass (x, t)).1 ht] at h
      by_cases hu : u = 0
      · rw [(hclass (y, u)).1 hu] at h
        obtain rfl : x = y := (Prod.mk.inj (he₁.injective h)).1
        rw [ht, hu]
      · obtain ⟨p, r, hr, hp⟩ := (hclass (y, u)).2 hu
        rw [hp] at h
        have := (Prod.mk.inj (he₁.injective h)).2
        simp [← this] at hr
    obtain ⟨p, r, hr, hp⟩ := (hclass (x, t)).2 ht
    rcases eq_or_ne u 0 with hu | hu
    · rw [(hclass (y, u)).1 hu, hp] at h
      simp [(Prod.mk.inj (he₁.injective h)).2] at hr
    obtain ⟨p', r', hr', hp'⟩ := (hclass (y, u)).2 hu
    have hrr : r = r' := by
      rw [hp, hp'] at h
      exact (Prod.mk.inj (he₁.injective h)).2
    subst hrr
    have htu : 0 < t * u := by
      have : 0 < t * u * r ^ 2 := by nlinarith [mul_pos hr hr']
      exact (mul_pos_iff_of_pos_right (lt_of_le_of_ne (sq_nonneg r) fun h0 => by
        rw [← h0, mul_zero] at this; exact this.false)).1 this
    rcases hcases (x, t) with hx | ⟨κ, hκ, hx⟩ <;> rcases hcases (y, u) with hy | ⟨ν, hν, hy⟩
    · rw [hEin _ hx, hEin _ hy] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
      have hn := congrArg norm h1
      simp only at h1 h2 hn hx hy
      obtain ⟨-, htη⟩ := hsmall x t ((abs_nonneg t).trans_lt hx) hx.le
      obtain ⟨-, huη⟩ := hsmall y u ((abs_nonneg u).trans_lt hy) hy.le
      rw [abs_le] at htη huη
      rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
      obtain rfl : t = u := by linarith
      rw [← hexp x, ← hexp y, h2, Subtype.ext (smul_right_injective ℂ (by linarith) h1)]
    · rw [hEin _ hx, hEout ν hν _ hy] at h
      refine absurd h.symm ((hout ν hν y u hy).2.2 (x, t) ?_)
      rcases hν with rfl | rfl <;> simpa using hx
    · rw [hEout κ hκ _ hx, hEin _ hy] at h
      refine absurd h ((hout κ hκ x t hx).2.2 (y, u) ?_)
      rcases hκ with rfl | rfl <;> simpa using hy
    · have hκν : κ = ν := by
        simp only at hx hy
        rcases hκ with rfl | rfl <;> rcases hν with rfl | rfl
        · rfl
        · nlinarith [(hbump0 _).trans hx, (hbump0 _).trans hy]
        · nlinarith [(hbump0 _).trans hx, (hbump0 _).trans hy]
        · rfl
      subst hκν
      rw [hEout κ hκ _ hx, hEout κ hκ _ hy] at h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (he₁.injective ((Hs κ).injective h))
      exact Prod.ext rfl (by linarith)
  have hEc : Continuous E := by
    have hA : IsClosed {q : Torus × ℝ | |q.2| ≤ lam q.1 ∧ Real.arccos (q.1.1 : ℂ).re ≤ a} :=
      (isClosed_le (by fun_prop) (hlamc.comp continuous_fst)).inter
        (isClosed_le (Real.continuous_arccos.comp (by fun_prop)) continuous_const)
    have hcl : closure {q : Torus × ℝ | |q.2| < lam q.1} ⊆
        {q | |q.2| ≤ lam q.1 ∧ Real.arccos (q.1.1 : ℂ).re ≤ a} :=
      closure_minimal (fun q hq => ⟨le_of_lt hq, by
        rw [hacos]; exact (hsmall q.1 q.2 ((abs_nonneg q.2).trans_lt hq) (le_of_lt hq)).1⟩) hA
    have hcl' : closure {q : Torus × ℝ | ¬ |q.2| < lam q.1} ⊆
        {q | lam q.1 ≤ 1 * q.2} ∪ {q | lam q.1 ≤ -1 * q.2} := by
      refine closure_minimal (fun q hq => ?_) ((isClosed_le (hlamc.comp continuous_fst)
        (by fun_prop)).union (isClosed_le (hlamc.comp continuous_fst) (by fun_prop)))
      rcases le_total 0 q.2 with h0 | h0
      · exact Or.inl (by simpa [abs_of_nonneg h0] using (not_lt.1 hq))
      · exact Or.inr (by simpa [abs_of_nonpos h0] using (not_lt.1 hq))
    have houtc : ∀ κ, Continuous (outer κ Hs) := fun κ => (Hs κ).continuous.comp
      (he₁.continuous.comp (continuous_fst.prodMk
        (continuous_snd.sub (continuous_const.mul (hlamc.comp continuous_fst)))))
    refine continuous_if (fun q hq => ?_) ?_ ?_
    · have h1 := hcl (frontier_subset_closure hq)
      have h3 : lam q.1 ≤ |q.2| := by
        have hopen : IsOpen {q : Torus × ℝ | |q.2| < lam q.1} :=
          isOpen_lt (by fun_prop) (hlamc.comp continuous_fst)
        rw [hopen.frontier_eq] at hq
        exact not_lt.1 hq.2
      have hqa : |ang q.1| ≤ a := hacos q.1 ▸ h1.2
      have heq : |q.2| = lam q.1 := le_antisymm h1.1 h3
      rcases le_or_gt 0 q.2 with h0 | h0
      · rw [if_pos h0]
        rw [abs_of_nonneg h0] at heq
        show inner q = Hs 1 (e₁ (q.1, q.2 - 1 * lam q.1))
        rw [show q.2 - 1 * lam q.1 = 0 by linarith, htorus 1 (Or.inl rfl) _ hqa, one_mul, ← heq]
      · rw [if_neg h0.not_ge]
        rw [abs_of_neg h0] at heq
        show inner q = Hs (-1) (e₁ (q.1, q.2 - -1 * lam q.1))
        rw [show q.2 - -1 * lam q.1 = 0 by linarith, htorus (-1) (Or.inr rfl) _ hqa,
          show -1 * lam q.1 = q.2 by linarith]
    · refine ContinuousOn.mono ?_ hcl
      refine hd.continuous.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      intro q hq
      refine ((continuousAt_arg_coe ?_).comp (f := fun q : Torus × ℝ => q.1.1)
        (by fun_prop)).continuousWithinAt
      linarith [(hacos q.1).symm.trans_le hq.2, Real.pi_gt_three]
    · refine ContinuousOn.mono ?_ hcl'
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le (hlamc.comp continuous_fst) (by fun_prop))
        (isClosed_le (hlamc.comp continuous_fst) (by fun_prop))
      · refine (houtc 1).continuousOn.congr fun q hq => ?_
        have := hEout 1 (Or.inl rfl) q hq
        rwa [show E q = _ from if_neg (not_lt.2 ((show lam q.1 ≤ 1 * q.2 from hq).trans
          (by simp [le_abs_self])))] at this
      · refine (houtc (-1)).continuousOn.congr fun q hq => ?_
        have := hEout (-1) (Or.inr rfl) q hq
        rwa [show E q = _ from if_neg (not_lt.2 ((show lam q.1 ≤ -1 * q.2 from hq).trans
          (by simp [neg_le_abs])))] at this
  refine ⟨E, hEc, hinj, fun x => ((hclass (x, 0)).1 rfl).trans (he₁0 x), η / 2, by linarith,
    by linarith, fun z s t hs ht => ?_⟩
  have hang' : ang (Circle.exp s, z) = s := hang z s (hs.trans (by linarith))
  rw [hEin _ (by show |t| < lam _; rw [hlam, hang', hbump1 s hs]; exact ht)]
  simp only [inner, hang']

end Canon

end
