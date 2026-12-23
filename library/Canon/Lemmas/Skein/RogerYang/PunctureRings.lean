/-
What the relations at a puncture leave out.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.PlaneLinks
import Canon.Lemmas.Skein.SqrtSign

/-!
# Rings around more than a puncture

A puncture ball of the plane that contains a circle around the origin lies over the whole disc.  So
a ring around two punctures is no small loop around either of them, and a ring around a puncture
and another ring at its own height is none.  A puncture triple changes nothing over the other
punctures.

## Main results

* `Skein.RogerYang.IsPunctureTriple.inter_fibre_eq`.
* `Skein.RogerYang.Plane.exists_ring_around_two_punctures`.
* `Skein.RogerYang.Plane.exists_ring_around_ring`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

/-- The three links of a puncture triple agree over every other puncture. -/
theorem IsPunctureTriple.inter_fibre_eq {Sbar : Type*} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v w : Sbar} {Lp Ll Lr : Link V}
    (h : IsPunctureTriple o v Lp Ll Lr) (hw : w ∈ V) (hwv : w ≠ v) :
    Lp.1 ∩ Prod.fst ⁻¹' {w} = Ll.1 ∩ Prod.fst ⁻¹' {w} ∧
      Lp.1 ∩ Prod.fst ⁻¹' {w} = Lr.1 ∩ Prod.fst ⁻¹' {w} := by
  obtain ⟨φ, ⟨-, ψ, f, -, hψ, hφ, hV⟩, -, -, -, hl, hr⟩ := h
  have hoff : ∀ x ∈ φ '' standardBall, x.1 ≠ w := by
    rintro _ ⟨p, hp, rfl⟩ rfl
    obtain ⟨h0, h1⟩ := (hV p hp).1 hw
    exact hwv (by rw [hφ, h0, h1, hψ])
  have key : ∀ {L : Link V}, Lp.1 \ φ '' standardBall = L.1 \ φ '' standardBall →
      Lp.1 ∩ Prod.fst ⁻¹' {w} = L.1 ∩ Prod.fst ⁻¹' {w} := fun h => by
    ext x
    have := Set.ext_iff.1 h x
    simp only [mem_sdiff] at this
    refine and_congr_left fun hx => ?_
    have hn : x ∉ φ '' standardBall := fun hx' => hoff x hx' hx
    simpa [hn] using this
  exact ⟨key hl, key hr⟩

namespace Plane

/-- A ball of the thickened plane that contains a flat circle around the origin lies over all points
inside the circle. -/
theorem exists_mem_standardBall_fst_eq {φ : EuclideanSpace ℝ (Fin 3) → E2 × ℝ} (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) {r : ℝ} (hr : 0 < r)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → (point (r * z.re) (r * z.im), (0 : ℝ)) ∈ φ '' standardBall) {x : E2}
    (hx : x 0 ^ 2 + x 1 ^ 2 < r ^ 2) : ∃ p ∈ standardBall, (φ p).1 = x := by
  by_contra! h
  let X : ℂ := ⟨x 0, x 1⟩
  let u : E2 × ℝ → ℂ := fun y => y.1 0 + y.1 1 * Complex.I - X
  have hu : Continuous u := by unfold u; fun_prop
  -- the vector from `x` has a square root on the ball
  let ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => WithLp.toLp 2 fun k => max (-3) (min 3 (p k))
  have hρ : EqOn (φ ∘ ρ) φ standardBall := fun p hp => congrArg φ (by
    ext k
    simp [ρ, (abs_le.1 (hp k)).1, (abs_le.1 (hp k)).2])
  obtain ⟨σ, hσ, hσ2⟩ : SqrtSection.HasSqrtOn u (φ '' standardBall) := by
    rw [← hρ.image_eq]
    refine SqrtSection.hasSqrtOn_image hu (hφ.comp (by fun_prop : Continuous ρ)) (fun p hp => ?_)
      isCompact_standardBall (hinj.congr hρ.symm)
    refine h (ρ p) (fun k => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) ?_
    have h0 := congrArg Complex.re hp
    have h1 := congrArg Complex.im hp
    ext i
    fin_cases i
    · simpa [u, X, sub_eq_zero] using h0
    · simpa [u, X, sub_eq_zero] using h1
  -- but none on the circle
  refine SqrtSection.not_hasSqrtOn_image_sphere (F := fun w => r * w - X) (a := X / r)
    (by fun_prop) (fun w _ w' _ hw => ?_) ?_ ?_
    ⟨fun w => σ (point (w + X).re (w + X).im, 0), ?_, ?_⟩
  · simpa [hr.ne'] using hw
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    refine lt_of_pow_lt_pow_left₀ 2 hr.le (lt_of_eq_of_lt ?_ hx)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  · show (r : ℂ) * (X / r) - X = 0
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), sub_self]
  · refine hσ.comp (by unfold point; fun_prop) ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hc z (by simpa using hz)
  · rintro _ ⟨z, hz, rfl⟩
    simpa [u, point, mul_assoc, ← mul_add] using hσ2 _ (hc z (by simpa using hz))

/-- The flat unit circle lies in the standard annulus. -/
theorem mem_standardAnnulus {z : ℂ} (hz : ‖z‖ = 1) :
    (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  exact ⟨rfl, h.ge, h.le.trans (by norm_num)⟩

/-- A flat ring around two punctures is no small loop around either of them. -/
theorem exists_ring_around_two_punctures :
    ∃ P : Link ({point 0 0, point (1 / 2) 0} : Set E2), P.1 = RibbonCurl.split '' standardAnnulus ∧
      ∀ v, ¬ IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) v (Link.empty _) P := by
  have hV : ∀ x ∈ ({point 0 0, point (1 / 2) 0} : Set E2), x 0 ^ 2 + x 1 ^ 2 < 1 := by
    rintro x (rfl | rfl) <;> norm_num [point]
  obtain ⟨P, hP⟩ := exists_link_framed (V := {point 0 0, point (1 / 2) 0})
    (RibbonCurl.splitLink RibbonCurl.annulusLink) (by
      rintro p hp h
      rw [RibbonCurl.coe_splitLink, RibbonCurl.coe_annulusLink] at hp
      obtain ⟨q, ⟨-, h1, -⟩, rfl⟩ := hp
      have := hV _ h
      simp only [RibbonCurl.split, sq] at this
      exact absurd h1 (not_le.2 (by simpa using this)))
  rw [RibbonCurl.coe_splitLink, RibbonCurl.coe_annulusLink] at hP
  refine ⟨P, hP, fun v => ?_⟩
  rintro ⟨φ, hφ, -, e⟩
  have hc : ∀ z : ℂ, ‖z‖ = 1 → (point (1 * z.re) (1 * z.im), (0 : ℝ)) ∈ φ '' standardBall :=
    fun z hz => image_mono standardAnnulus_subset_standardBall <| by
      rw [← empty_union (φ '' standardAnnulus), show (∅ : Set (E2 × ℝ)) = (Link.empty _).1 from rfl,
        ← e, hP]
      exact ⟨!₂[z.re, z.im, 0], mem_standardAnnulus hz, by simp [RibbonCurl.split, point]⟩
  obtain ⟨-, ψ, f, -, hψ, hf, hfib⟩ := id hφ
  have key : ∀ x ∈ ({point 0 0, point (1 / 2) 0} : Set E2), x = v := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := exists_mem_standardBall_fst_eq hφ.1.1.continuous hφ.1.2.2 one_pos
      hc (by simpa using hV x hx)
    obtain ⟨h0, h1⟩ := (hfib p hp).1 hx
    rw [hf, h0, h1, hψ]
  have h := (key _ (.inl rfl)).trans (key _ (.inr rfl)).symm
  norm_num [point_eq_iff] at h

/-- A flat ring around a puncture and around another flat ring at its height is no small loop: each
puncture ball with that ring meets the other one. -/
theorem exists_ring_around_ring :
    ∃ L L' : Link ({point 0 0} : Set E2), L.1 = RibbonCurl.split '' standardAnnulus ∧
      L'.1 = L.1 ∪ RibbonCurl.split '' Kink.flatAnnulus 5 10 ∧
      ¬ IsPunctureLoopUnion (Manifold.Orientation.euclidean 2) (point 0 0) L L' := by
  have hL : ∀ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (∀ p ∈ (K : Set (EuclideanSpace ℝ (Fin 3))), 1 ≤ p 0 * p 0 + p 1 * p 1) →
        ∃ L : Link ({point 0 0} : Set E2), L.1 = RibbonCurl.split '' K := fun K hK => by
    rw [← RibbonCurl.coe_splitLink]
    refine exists_link_framed _ fun p hp h => ?_
    rw [RibbonCurl.coe_splitLink] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h0, h1⟩ := point_eq_iff.1 (show point (q 0) (q 1) = point 0 0 from h)
    have := hK q hq
    rw [h0, h1] at this
    norm_num at this
  obtain ⟨L, hL1⟩ := hL RibbonCurl.annulusLink fun p hp => hp.2.1
  obtain ⟨B, hB⟩ := hL Kink.bigAnnulus fun p hp => by
    rw [Kink.coe_bigAnnulus] at hp
    nlinarith [hp.2.1]
  rw [RibbonCurl.coe_annulusLink] at hL1
  rw [Kink.coe_bigAnnulus] at hB
  have hd : Disjoint L.1 B.1 := by
    rw [hL1, hB, disjoint_image_iff RibbonCurl.injective_split, Set.disjoint_left]
    rintro p ⟨-, -, h⟩ ⟨-, h', -⟩
    nlinarith
  obtain ⟨L', hL'⟩ := exists_link_union L B hd
  refine ⟨L, L', hL1, hB ▸ hL', ?_⟩
  rintro ⟨χ, hχ, hdis, e⟩
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 →
      (point (5 * z.re) (5 * z.im), (0 : ℝ)) ∈ χ '' standardAnnulus := fun z hz => by
    have h : (point (5 * z.re) (5 * z.im), (0 : ℝ)) ∈ B.1 := by
      have h1 : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [hB]
      refine ⟨!₂[5 * z.re, 5 * z.im, 0], ⟨rfl, ?_⟩, by simp [RibbonCurl.split, point]⟩
      constructor <;> simp <;> nlinarith
    exact ((hL' ▸ e).subset (.inr h)).resolve_left (disjoint_right.1 hd h)
  obtain ⟨-, ψ, f, -, -, hf, -⟩ := id hχ
  obtain ⟨p, hp, hx⟩ := exists_mem_standardBall_fst_eq hχ.1.1.continuous hχ.1.2.2 (r := 5)
    (by norm_num) (fun z hz => image_mono standardAnnulus_subset_standardBall (hcirc z hz))
    (x := point 1 0)
    (by norm_num [point])
  have hf0 : f 0 = 0 := by
    obtain ⟨q, ⟨hq, -⟩, h⟩ := hcirc 1 norm_one
    rw [hf, hq] at h
    exact congrArg Prod.snd h
  have hmem : (point 1 0, (0 : ℝ)) ∈ χ '' standardBall := by
    refine ⟨!₂[p 0, p 1, 0], fun k => ?_, ?_⟩
    · fin_cases k
      exacts [hp 0, hp 1, by simp]
    · rw [hf] at hx ⊢
      exact Prod.ext hx hf0
  refine disjoint_left.1 hdis hmem ?_
  rw [hL1]
  exact ⟨!₂[1, 0, 0], ⟨rfl, by simp⟩, by simp [RibbonCurl.split, point]⟩

end Plane

end Skein.RogerYang
