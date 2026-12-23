import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Topology.MovePoint

/-!
# The map to the circle dual to a short arc across a band

An arc across a band from one of its sides to the other gives a map to the circle, off the two
ends of the arc, which turns once along the core of the band.

## Main results

* `Canon.IsAnnularBand.exists_circleMap_arc`
* `Canon.IsAnnularBand.exists_circleMap_of_sides`: the ends moved along the sides.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Band

/-- Round the unit circle at height `s` the value turns once, ever faster near `1` as `|s|`
approaches `1`; beyond it is `1`. -/
def arcTurn (q : Circle × ℝ) : ℂ :=
  if |q.2| < 1 then ((|q.2| : ℝ) - (q.1 : ℂ)) / (1 - (|q.2| : ℝ) * (q.1 : ℂ)) else 1

lemma norm_arcTurn (q : Circle × ℝ) : ‖arcTurn q‖ = 1 := by
  rw [arcTurn]
  split_ifs with h
  · set r : ℝ := |q.2|
    set z : ℂ := (q.1 : ℂ)
    have hz : z * (starRingEnd ℂ) z = 1 := by
      simp [z, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    have he : (1 : ℂ) - (r : ℂ) * z = z * (starRingEnd ℂ) (z - r) * 1 := by
      rw [map_sub, Complex.conj_ofReal, mul_sub, hz]; ring
    have hne : (1 : ℂ) - (r : ℂ) * z ≠ 0 := fun h0 => by
      have h1 := congrArg norm (sub_eq_zero.1 h0)
      simp [z, r, abs_of_nonneg, Circle.norm_coe] at h1
      simp only [r] at h
      linarith
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne), he, norm_mul, norm_mul, norm_one,
      mul_one, Complex.norm_conj, Circle.norm_coe, one_mul, norm_sub_rev]
  · exact norm_one

/-- The turn is continuous off the two points `(1, ±1)`. -/
lemma continuousAt_arcTurn {q : Circle × ℝ} (h : q ≠ (1, 1)) (h' : q ≠ (1, -1)) :
    ContinuousAt arcTurn q := by
  set F : Circle × ℝ → ℂ := fun p =>
    ((min 1 |p.2| : ℝ) - (p.1 : ℂ)) / (1 - (min 1 |p.2| : ℝ) * (p.1 : ℂ))
  rcases lt_or_ge 1 |q.2| with hs | hs
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds hs]
      with p hp
    rw [arcTurn, if_neg (not_lt.2 (le_of_lt (show 1 < |p.2| from hp)))]
  have hden : ∀ p : Circle × ℝ, (p.1 ≠ 1 ∨ |p.2| < 1) →
      (1 : ℂ) - (min 1 |p.2| : ℝ) * (p.1 : ℂ) ≠ 0 := by
    intro p hp h0
    have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (abs_nonneg _))] at h1
    rw [← h1, Complex.ofReal_one, one_mul, sub_eq_zero] at h0
    rcases hp with hp | hp
    · exact hp (Circle.ext h0.symm)
    · rw [min_eq_right hp.le] at h1; linarith
  have hq : q.1 ≠ 1 ∨ |q.2| < 1 := by
    rcases hs.lt_or_eq with hs | hs
    · exact .inr hs
    · refine .inl fun h1 => ?_
      rcases (abs_eq zero_le_one).1 hs with hs | hs
      · exact h (Prod.ext h1 hs)
      · exact h' (Prod.ext h1 hs)
  have hopen : IsOpen {p : Circle × ℝ | p.1 ≠ 1 ∨ |p.2| < 1} :=
    (isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hF : ContinuousAt F q := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (hden q hq)
  refine hF.congr ?_
  filter_upwards [hopen.mem_nhds hq] with p hp
  by_cases hp1 : |p.2| < 1
  · simp only [F, arcTurn, if_pos hp1, min_eq_right hp1.le]
  · simp only [F, arcTurn, if_neg hp1, min_eq_left (not_lt.1 hp1), Complex.ofReal_one, one_mul]
    exact div_self fun h0 => hden p hp (by rw [min_eq_left (not_lt.1 hp1), Complex.ofReal_one,
      one_mul, h0])

end Band

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]


/-- Off two points on the two sides of a band there is a map to the circle which turns once along
its core. -/
theorem IsAnnularBand.exists_circleMap_arc {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) :
    ∃ φ : C(({e (0, 1), e (0, -1)}ᶜ : Set M), Circle),
      (∀ (t : ℝ) (x : ({e (0, 1), e (0, -1)}ᶜ : Set M)), (x : M) = e (t, 0) →
        φ x = Circle.exp (Real.pi + 2 * Real.pi * t)) ∧
      ∀ x : ({e (0, 1), e (0, -1)}ᶜ : Set M), (x : M) ∉ range e → φ x = 1 := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  set g : Circle × ℝ → ℂ := Band.arcTurn
  set G : M → ℂ := extend b g fun _ => 1
  have hG : ∀ q, G (b q) = g q := fun q => hb.injective.extend_apply _ _ q
  set K : Set M := b '' ((univ : Set Circle) ×ˢ Icc (-1) 1)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
  have hG1 : ∀ x ∉ K, G x = 1 := fun x hx => by
    by_cases h : x ∈ range b
    · obtain ⟨q, rfl⟩ := h
      rw [hG]
      exact if_neg fun hq => hx ⟨q, ⟨trivial, abs_le.1 (le_of_lt hq)⟩, rfl⟩
    · exact extend_apply' _ _ _ h
  have hnorm : ∀ x, ‖G x‖ = 1 := fun x => by
    by_cases h : x ∈ range b
    · obtain ⟨q, rfl⟩ := h
      rw [hG]; exact Band.norm_arcTurn q
    · rw [show G x = 1 from extend_apply' _ _ _ h, norm_one]
  have hone : ∀ s, b (1, s) = e (0, s) := fun s => by simpa using hbe 0 s
  have hout : ∀ x ∉ range e, G x = 1 := fun x hx => by
    refine extend_apply' g (fun _ => 1) x ?_
    rintro ⟨q, hq⟩
    obtain ⟨u, hu⟩ := Circle.exp_surjective q.1
    refine hx ⟨(u / (2 * Real.pi), q.2), ?_⟩
    rw [← hq, ← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]
  refine ⟨⟨fun x => ⟨G x, mem_sphere_zero_iff_norm.2 (hnorm x)⟩, ?_⟩, fun t x hx => ?_,
    fun x hx => Circle.ext ((hout _ hx).trans Circle.coe_one.symm)⟩
  · refine (continuous_iff_continuousAt.2 fun ⟨x, hx⟩ => ?_).subtype_mk _
    show ContinuousAt (G ∘ Subtype.val) _
    refine ContinuousAt.comp ?_ continuous_subtype_val.continuousAt
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    by_cases h : x ∈ range b
    · obtain ⟨q, rfl⟩ := h
      rw [← hb.continuousAt_iff, show G ∘ b = g from funext hG]
      exact Band.continuousAt_arcTurn (fun hq => hx.1 (by rw [hq, hone]))
        fun hq => hx.2 (by rw [hq, hone])
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        (hK.isOpen_compl.mem_nhds fun hxK => h (image_subset_range _ _ hxK))
        fun y hy => (hG1 y hy).symm)
  · refine Circle.ext ?_
    show G x = _
    rw [hx, ← hbe, hG, Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp [g, Band.arcTurn, Circle.coe_exp]

/-- The ends of the arc may be moved along open connected sides of the band: off any two points in
them some map to the circle turns once along the core and is constant off the sides and the
band. -/
theorem IsAnnularBand.exists_circleMap_of_sides {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    {A B : Set M} (hA : IsOpen A) (hAc : IsPreconnected A) (hB : IsOpen B) (hBc : IsPreconnected B)
    (hAB : Disjoint A B) (hpos : e (0, 1) ∈ A) (hneg : e (0, -1) ∈ B)
    (hcore : ∀ t, e (t, 0) ∉ A ∪ B) {a b : M} (ha : a ∈ A) (hb : b ∈ B) :
    ∃ ψ : C(({a, b}ᶜ : Set M), Circle),
      (∀ (t : ℝ) (x : ({a, b}ᶜ : Set M)), (x : M) = e (t, 0) →
        ψ x = Circle.exp (2 * Real.pi * t)) ∧
      ∃ c, ∀ x : ({a, b}ᶜ : Set M), (x : M) ∉ A ∪ B → (x : M) ∉ range e → ψ x = c := by
  obtain ⟨u, hu, hufix⟩ := exists_homeomorph_move (EuclideanSpace ℝ (Fin 2)) hA hAc hpos ha
  obtain ⟨v, hv, hvfix⟩ := exists_homeomorph_move (EuclideanSpace ℝ (Fin 2)) hB hBc hneg hb
  set h := u.trans v
  have hha : h (e (0, 1)) = a := by
    show v (u (e (0, 1))) = a
    rw [hu, hvfix a (disjoint_left.1 hAB ha)]
  have hhb : h (e (0, -1)) = b := by
    show v (u (e (0, -1))) = b
    rw [hufix _ (disjoint_right.1 hAB hneg), hv]
  have hfix : ∀ x ∉ A ∪ B, h.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq]
    show x = v (u x)
    rw [hufix x fun h' => hx (.inl h'), hvfix x fun h' => hx (.inr h')]
  obtain ⟨Φ, hΦ, hΦ1⟩ := he.exists_circleMap_arc
  have hmap : ∀ y : ({a, b}ᶜ : Set M), h.symm y ∈ ({e (0, 1), e (0, -1)}ᶜ : Set M) := fun y hy => by
    rcases hy with hy | hy
    · exact y.2 (.inl ((h.apply_symm_apply _).symm.trans ((congrArg h hy).trans hha)))
    · exact y.2 (.inr ((h.apply_symm_apply _).symm.trans ((congrArg h hy).trans hhb)))
  refine ⟨⟨fun y => Φ ⟨h.symm y, hmap y⟩ * Circle.exp (-Real.pi),
    (Φ.continuous.comp ((h.symm.continuous.comp continuous_subtype_val).subtype_mk _)).mul
      continuous_const⟩, fun t x hx => ?_, 1 * Circle.exp (-Real.pi), fun x hx hxe => ?_⟩
  · show Φ ⟨h.symm x, _⟩ * _ = _
    rw [hΦ t _ (by show h.symm x = _; rw [hx, hfix _ (hcore t)]), ← Circle.exp_add]
    congr 1
    ring
  · show Φ ⟨h.symm x, _⟩ * _ = _
    rw [hΦ1 _ (by show h.symm (x : M) ∉ _; rwa [hfix _ hx])]

end Canon
