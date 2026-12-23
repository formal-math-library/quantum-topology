/-
Three kinds of homeomorphisms of a normed space used in the ball-to-ball theorem.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Radial, conical and sliding homeomorphisms

* `TopologicalFour.BallToBall.radial`: rescaling outside a round ball.
* `TopologicalFour.BallToBall.exists_cone`: the cone over a homeomorphism of the unit sphere.
* `TopologicalFour.BallToBall.exists_slide`: sliding along a vector with a Lipschitz speed.
* `TopologicalFour.BallToBall.exists_generic_slide`: a slide moves countably many points off a
  closed set without interior, in both directions.
-/

open Set Metric Filter
open scoped Topology NNReal

noncomputable section

namespace TopologicalFour.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factor of the radial map which fixes the ball of radius `a` and multiplies the distance
from it by `c`. -/
def radialFactor (a c t : ℝ) : ℝ := 1 + (c - 1) * (1 - a / max a t)

theorem radialFactor_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    0 < radialFactor a c t := by
  have h0 : 0 < a / max a t := div_pos ha (lt_max_of_lt_left ha)
  have h1 : a / max a t ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) (le_max_of_le_left ha.le)
  rw [radialFactor]
  nlinarith [mul_nonneg hc.le (sub_nonneg.2 h1)]

theorem radialFactor_mul_of_le {a c t : ℝ} (ha : 0 < a) (h : t ≤ a) :
    radialFactor a c t = 1 := by
  simp [radialFactor, max_eq_left h, div_self ha.ne']

theorem radialFactor_mul_of_ge {a c t : ℝ} (ha : 0 < a) (h : a ≤ t) :
    radialFactor a c t * t = a + c * (t - a) := by
  have ht : t ≠ 0 := (ha.trans_le h).ne'
  rw [radialFactor, max_eq_right h]
  field_simp
  ring

theorem radialFactor_inverse {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) :
    radialFactor a c⁻¹ (radialFactor a c t * t) * radialFactor a c t = 1 := by
  rcases le_total t a with h | h
  · simp [radialFactor_mul_of_le ha h]
  · have ht : 0 < t := ha.trans_le h
    have e := radialFactor_mul_of_ge (c := c) ha h
    have hge : a ≤ radialFactor a c t * t := by rw [e]; nlinarith
    have e' := radialFactor_mul_of_ge (c := c⁻¹) ha hge
    rw [e, show a + c⁻¹ * (a + c * (t - a) - a) = t by field_simp; ring, ← e, ← mul_assoc] at e'
    exact (mul_left_eq_self₀.1 e').resolve_right ht.ne'

/-- The homeomorphism which fixes the ball of radius `a` and multiplies distances from it by
`c` along rays. -/
def radial {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : E ≃ₜ E where
  toFun p := radialFactor a c ‖p‖ • p
  invFun p := radialFactor a c⁻¹ ‖p‖ • p
  left_inv p := by
    simp only [norm_smul, Real.norm_of_nonneg (radialFactor_pos ha hc _).le, smul_smul,
      radialFactor_inverse ha hc, one_smul]
  right_inv p := by
    have h := radialFactor_inverse (t := ‖p‖) ha (inv_pos.2 hc)
    rw [inv_inv] at h
    simp only [norm_smul, Real.norm_of_nonneg (radialFactor_pos ha (inv_pos.2 hc) _).le,
      smul_smul, h, one_smul]
  continuous_toFun := by
    refine Continuous.smul ?_ continuous_id
    unfold radialFactor
    exact continuous_const.add (continuous_const.mul (continuous_const.sub
      (continuous_const.div (continuous_const.max continuous_norm)
        fun p => (lt_max_of_lt_left ha).ne')))
  continuous_invFun := by
    refine Continuous.smul ?_ continuous_id
    unfold radialFactor
    exact continuous_const.add (continuous_const.mul (continuous_const.sub
      (continuous_const.div (continuous_const.max continuous_norm)
        fun p => (lt_max_of_lt_left ha).ne')))

theorem radial_of_norm_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {p : E} (hp : ‖p‖ ≤ a) :
    radial ha hc p = p := by
  change radialFactor a c ‖p‖ • p = p
  rw [radialFactor_mul_of_le ha hp, one_smul]

theorem norm_radial {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {p : E} (hp : a ≤ ‖p‖) :
    ‖radial ha hc p‖ = a + c * (‖p‖ - a) := by
  change ‖radialFactor a c ‖p‖ • p‖ = _
  rw [norm_smul, Real.norm_of_nonneg (radialFactor_pos ha hc _).le, radialFactor_mul_of_ge ha hp]

/-- **The cone.**  A map which is injective and continuous on the unit sphere and maps it onto
itself extends to a homeomorphism of the space keeping norms. -/
theorem exists_cone [FiniteDimensional ℝ E] {f : E → E} (hf : ContinuousOn f (sphere 0 1))
    (hb : BijOn f (sphere 0 1) (sphere 0 1)) :
    ∃ C : E ≃ₜ E, EqOn C f (sphere 0 1) ∧ ∀ p, ‖C p‖ = ‖p‖ := by
  classical
  set g := Function.invFunOn f (sphere 0 1)
  have hinv : InvOn g f (sphere 0 1) (sphere 0 1) := hb.invOn_invFunOn
  have hgm : MapsTo g (sphere 0 1) (sphere 0 1) := hb.surjOn.mapsTo_invFunOn
  have hgc : ContinuousOn g (sphere 0 1) := by
    intro q hq
    rw [ContinuousWithinAt]
    refine tendsto_of_seq_tendsto fun u hu => ?_
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hu2)
    obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
      (x := fun n => g (u (ns (n + N)))) fun n => hgm (hN _ (Nat.le_add_left _ _))
    refine ⟨fun n => φ n + N, ?_⟩
    suffices x = g q by rw [← this]; exact hlim
    have h1 : Tendsto (fun n => f (g (u (ns (φ n + N))))) atTop (𝓝 (f x)) :=
      (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun n => hgm (hN _ (Nat.le_add_left _ _))⟩)
    have h2 : Tendsto (fun n => f (g (u (ns (φ n + N))))) atTop (𝓝 q) := by
      refine ((hu1.comp hns).comp
        ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)).congr fun n => ?_
      exact (hinv.2 (hN _ (Nat.le_add_left _ _))).symm
    rw [← tendsto_nhds_unique h1 h2, hinv.1 hx]
  -- a map keeping norms is continuous at the origin
  let cone : (E → E) → E → E := fun φ p => ‖p‖ • φ (‖p‖⁻¹ • p)
  have hunit : ∀ p : E, p ≠ 0 → ‖p‖⁻¹ • p ∈ sphere (0 : E) 1 := fun p hp => by
    simp [norm_smul, norm_ne_zero_iff.2 hp]
  have hnorm : ∀ φ, MapsTo φ (sphere (0 : E) 1) (sphere 0 1) → ∀ p, ‖cone φ p‖ = ‖p‖ := by
    intro φ hφ p
    rcases eq_or_ne p 0 with rfl | hp
    · simp [cone]
    · simp [cone, norm_smul, mem_sphere_zero_iff_norm.1 (hφ (hunit p hp))]
  have hcont : ∀ φ, MapsTo φ (sphere (0 : E) 1) (sphere 0 1) → ContinuousOn φ (sphere 0 1) →
      Continuous (cone φ) := by
    intro φ hφ hc
    rw [continuous_iff_continuousAt]
    intro p
    rcases eq_or_ne p 0 with rfl | hp
    · rw [ContinuousAt, show cone φ 0 = 0 by simp [cone]]
      refine squeeze_zero_norm' (Eventually.of_forall fun q => (hnorm φ hφ q).le) ?_
      simpa using (continuous_norm.tendsto (0 : E))
    · have h1 : ContinuousOn (cone φ) {q : E | q ≠ 0} :=
        continuous_norm.continuousOn.smul (hc.comp
          ((continuous_norm.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.2 hq).smul
            continuousOn_id) hunit)
      exact h1.continuousAt (isOpen_ne.mem_nhds hp)
  have hleft : ∀ φ χ, MapsTo φ (sphere (0 : E) 1) (sphere 0 1) →
      LeftInvOn χ φ (sphere (0 : E) 1) → ∀ p, cone χ (cone φ p) = p := by
    intro φ χ hφ hl p
    change ‖cone φ p‖ • χ (‖cone φ p‖⁻¹ • cone φ p) = p
    rw [hnorm φ hφ]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · simp only [cone]
      rw [inv_smul_smul₀ (norm_ne_zero_iff.2 hp), hl (hunit p hp),
        smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]
  refine ⟨⟨⟨cone f, cone g, hleft f g hb.mapsTo hinv.1, hleft g f hgm hinv.2⟩,
    hcont f hb.mapsTo hf, hcont g hgm hgc⟩, fun p hp => ?_, hnorm f hb.mapsTo⟩
  change ‖p‖ • f (‖p‖⁻¹ • p) = f p
  rw [mem_sphere_zero_iff_norm.1 hp]
  simp

/-- **A slide.**  With a speed `φ` of small Lipschitz constant, `p ↦ p + φ p • v` is a
homeomorphism. -/
theorem exists_slide [FiniteDimensional ℝ E] {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {v : E} (hv : L * ‖v‖₊ < 1) : ∃ h : E ≃ₜ E, ∀ p, h p = p + φ p • v := by
  have key : ApproximatesLinearOn (fun p => p + φ p • v)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (L * ‖v‖₊) := by
    intro x _ y _
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      show x + φ x • v - (y + φ y • v) - (x - y) = (φ x - φ y) • v by rw [sub_smul]; abel,
      norm_smul, NNReal.coe_mul, coe_nnnorm, mul_right_comm]
    gcongr
    simpa [dist_eq_norm] using hφ.dist_le_mul x y
  have hc : Subsingleton E ∨
      L * ‖v‖₊ < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using hv)
  exact ⟨key.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ E) _ hc, fun p => rfl⟩

/-- The image and the preimage of a countable set under a generic slide avoid a closed set
without interior, among the points which move. -/
theorem exists_generic_slide [FiniteDimensional ℝ E] {φ : E → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hsupp : HasCompactSupport φ) {A A' K K' : Set E}
    (hA : A.Countable) (hA' : A'.Countable) (hK : IsClosed K) (hK0 : interior K = ∅)
    (hK' : IsClosed K') (hK0' : interior K' = ∅) {c : ℝ} (hc : 0 < c) :
    ∃ (v : E) (h : E ≃ₜ E), ‖v‖ ≤ c ∧ (∀ p, h p = p + φ p • v) ∧
      (∀ s ∈ A, φ s ≠ 0 → h s ∉ K) ∧ ∀ t ∈ A', φ t ≠ 0 → h.symm t ∉ K' := by
  -- slides shorter than `b` are homeomorphisms
  obtain ⟨b, hb0, hbc, hbL⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ c ∧ (L : ℝ) * b < 1 := by
    refine ⟨min c (1 / (L + 1)), lt_min hc (by positivity), min_le_left _ _, ?_⟩
    calc (L : ℝ) * min c (1 / (L + 1)) ≤ L * (1 / (L + 1)) := by gcongr; exact min_le_right _ _
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hslide : ∀ {v : E}, ‖v‖ ≤ b → ∃ h : E ≃ₜ E, ∀ p, h p = p + φ p • v := fun {v} hv => by
    refine exists_slide hφ ?_
    rw [← NNReal.coe_lt_coe]
    push_cast
    nlinarith [L.coe_nonneg]
  have : Countable {s // s ∈ A ∧ φ s ≠ 0} := (hA.mono fun s hs => hs.1).to_subtype
  have : Countable {t // t ∈ A' ∧ φ t ≠ 0} := (hA'.mono fun t ht => ht.1).to_subtype
  let bad : {s // s ∈ A ∧ φ s ≠ 0} ⊕ {t // t ∈ A' ∧ φ t ≠ 0} → Set E := Sum.elim
    (fun s => (fun v => (s : E) + φ s • v) ⁻¹' K)
    (fun t => Prod.fst '' {z : E × E |
      ‖z.1‖ ≤ b ∧ z.2 ∈ K' ∧ z.2 + φ z.2 • z.1 = (t : E)})
  have hclosed : ∀ i, IsClosed (bad i) := by
    rintro (s | t)
    · exact hK.preimage (by fun_prop)
    · refine (IsCompact.image ?_ continuous_fst).isClosed
      refine ((isCompact_closedBall (0 : E) b).prod (hsupp.union
        (isCompact_singleton (x := (t : E))))).of_isClosed_subset ?_ fun z hz => ?_
      · have := hφ.continuous
        exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
          ((hK'.preimage continuous_snd).inter
            (isClosed_eq (by fun_prop) continuous_const))
      · refine ⟨mem_closedBall_zero_iff.2 hz.1, ?_⟩
        by_cases h : φ z.2 = 0
        · exact Or.inr (by simpa [h] using hz.2.2)
        · exact Or.inl (subset_tsupport φ h)
  have hint : ∀ i, interior (bad i) ∩ ball 0 b = ∅ := by
    rintro (⟨s, -, hs⟩ | ⟨t, -, ht⟩) <;> rw [eq_empty_iff_forall_notMem] <;>
      rintro v₀ ⟨hv₀, hvb⟩
    · have : interior ((fun v => s + φ s • v) ⁻¹' K) = ∅ := by
        let e : E ≃ₜ E := (Homeomorph.smulOfNeZero (φ s) hs).trans (Homeomorph.addLeft s)
        change interior (e ⁻¹' K) = ∅
        rw [← e.preimage_interior, hK0, preimage_empty]
      exact notMem_empty v₀ (this ▸ hv₀)
    · set O : Set E := {p | φ p ≠ 0 ∧
        (φ p)⁻¹ • (t - p) ∈ interior (bad (Sum.inr ⟨t, ‹_›, ht⟩)) ∩ ball 0 b}
      have hO : IsOpen O := by
        have hcont : ContinuousOn (fun p => (φ p)⁻¹ • (t - p)) {p | φ p ≠ 0} :=
          (hφ.continuous.continuousOn.inv₀ fun p hp => hp).smul
            (continuous_const.sub continuous_id).continuousOn
        exact hcont.isOpen_inter_preimage (isOpen_ne.preimage hφ.continuous)
          (isOpen_interior.inter isOpen_ball)
      obtain ⟨⟨v, p⟩, ⟨-, -, hp⟩, rfl⟩ := interior_subset hv₀
      change p + φ p • v = t at hp
      have hp0 : φ p ≠ 0 := fun h => ht (by rw [← hp]; simp [h])
      have hpO : p ∈ O := ⟨hp0, by
        have e : (φ p)⁻¹ • (t - p) = v := by
          rw [← hp, add_sub_cancel_left, inv_smul_smul₀ hp0]
        rw [e]; exact ⟨hv₀, hvb⟩⟩
      refine notMem_empty p (hK0' ▸ interior_maximal (fun p' hp' => ?_) hO hpO)
      obtain ⟨hp0', hv', hvb'⟩ := hp'
      obtain ⟨⟨v', p''⟩, ⟨hv'', hpK, he⟩, hve⟩ := interior_subset hv'
      obtain ⟨h, hh⟩ := hslide hv''
      have : p' = p'' := h.injective (by
        have hve' : v' = (φ p')⁻¹ • (t - p') := hve
        rw [hh, hh, he, hve', smul_inv_smul₀ hp0', add_sub_cancel])
      exact this ▸ hpK
  obtain ⟨v, hv, hbad⟩ : ∃ v ∈ ball (0 : E) b, ∀ i, v ∉ bad i := by
    by_contra! hcon
    have hcover : ball (0 : E) b ⊆ ⋃ i, bad i := fun v hv => mem_iUnion.2 (hcon v hv)
    have hd := (IsGδ.univ (X := E)).dense_iUnion_interior_of_closed dense_univ
      (f := fun o : Option _ => o.elim (ball (0 : E) b)ᶜ bad)
      (fun o => by cases o <;> first | exact isOpen_ball.isClosed_compl | exact hclosed _)
      (fun v _ => by
        by_cases h : v ∈ ball (0 : E) b
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover h)
          exact mem_iUnion.2 ⟨some i, hi⟩
        · exact mem_iUnion.2 ⟨none, h⟩)
    obtain ⟨v, hv1, hv2⟩ := hd.exists_mem_open isOpen_ball ⟨(0 : E), mem_ball_self hb0⟩
    obtain ⟨o, ho⟩ := mem_iUnion.1 hv1
    cases o with
    | none => exact interior_subset ho hv2
    | some i => exact notMem_empty v ((hint i) ▸ ⟨ho, hv2⟩)
  have hvb : ‖v‖ ≤ b := (mem_ball_zero_iff.1 hv).le
  obtain ⟨h, hh⟩ := hslide hvb
  refine ⟨v, h, hvb.trans hbc, hh, fun s hs hs0 hK' => hbad (Sum.inl ⟨s, hs, hs0⟩) ?_,
    fun t ht ht0 hK'' => hbad (Sum.inr ⟨t, ht, ht0⟩) ⟨(v, h.symm t), ⟨hvb, hK'', ?_⟩, rfl⟩⟩
  · change s + φ s • v ∈ K
    rw [← hh]; exact hK'
  · change h.symm t + φ (h.symm t) • v = t
    rw [← hh, h.apply_symm_apply]

end TopologicalFour.BallToBall
