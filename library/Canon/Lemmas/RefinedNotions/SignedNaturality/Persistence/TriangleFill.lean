/-
Fields of linear maps that carry `i` to a family of complex structures on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.StructureFill
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.CornerFill

/-!
# Filling in fields on the triangle

On the triangle a family of complex structures is given which is `i` for one parameter and stands
still near the three corners.  Fields on the edges and at the corners that carry `i` to these
structures are continued to the triangle: near the middle corner by the field there, away from it as
on the strip, and then replaced by the part that intertwines.

## Main definitions

* `RefinedNotions.IsMovingField`: fields along a line that carry `i` to moving structures.

## Main results

* `RefinedNotions.exists_triangleStructureFill`: the fields on the triangle.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate
  cornerCoordinate_cornerPoint exists_forall_norm_cornerPoint_lt)

noncomputable section

namespace RefinedNotions

/-- The first coordinate at the middle corner, continued to the whole triangle. -/
theorem exists_cornerAngle : ∃ θ : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ θ triangleStrip ∧
    MapsTo θ triangleStrip (Icc 0 1) ∧
      ∀ p ∈ triangleStrip, p.1 ≤ 1 / 4 → θ p = (cornerCoordinate p).1 := by
  let f (s : ℝ) : ℝ := s * (1 - 3 / 4 * Real.smoothTransition (4 * s - 1))
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul (contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))
  have hfs : ∀ p ∈ triangleStrip, (f p.1, p.2) ∈ triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2} := by
    rintro ⟨s, t⟩ ⟨⟨⟨hs0, hs1⟩, -⟩, hne⟩
    have h0 := Real.smoothTransition.nonneg (4 * s - 1)
    have h1 := Real.smoothTransition.le_one (4 * s - 1)
    have hfs : f s ≤ s := mul_le_of_le_one_right hs0 (by linarith)
    refine ⟨⟨⟨⟨mul_nonneg hs0 (by linarith), hfs.trans hs1⟩, mem_univ _⟩, fun h => hne ?_⟩, ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact Prod.ext h2 h3
      · linarith
    · show f s < 1 / 2
      rcases lt_or_ge s (1 / 2) with h | h
      · exact hfs.trans_lt h
      · show s * (1 - 3 / 4 * Real.smoothTransition (4 * s - 1)) < 1 / 2
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
  refine ⟨fun p => (cornerCoordinate (f p.1, p.2)).1, ?_, fun p hp => ?_, fun p hp hs => ?_⟩
  · exact contDiff_fst.comp_contDiffOn (contDiffOn_cornerCoordinate.comp
      ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hfs)
  · exact (cornerCoordinate_mem (hfs p hp).1 (hfs p hp).2).1.1
  · have : f p.1 = p.1 := by
      show p.1 * (1 - 3 / 4 * Real.smoothTransition (4 * p.1 - 1)) = p.1
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    show (cornerCoordinate (f p.1, p.2)).1 = _
    rw [this]

variable {d : ℕ} {a₀ : ℝ}

/-- The fields `m a` along the set `I` of a line are continuous in `a`, carry `i` to the structures
`A a` and are one for `a = a₀`. -/
structure IsMovingField (a₀ : ℝ) (A : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (I : Set ℝ)
    (m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × ℝ => m q.1 q.2) (univ ×ˢ I)
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (m a) I
  map_mulI : ∀ a, ∀ t ∈ I, A a t * m a t = m a t * Gauge.mulI d
  eq_one : ∀ t ∈ I, m a₀ t = 1

/-- A field off the time zero, made one near that time. -/
theorem IsMovingField.cut {A u : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : IsMovingField a₀ A {0}ᶜ u) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : χ =ᶠ[𝓝 0] 0) :
    (Continuous fun q : ℝ × ℝ => 1 + χ q.2 • (u q.1 q.2 - 1)) ∧
      ∀ a, ContDiff ℝ ∞ fun t => 1 + χ t • (u a t - 1) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨a, t⟩ => ?_, fun a => contDiff_iff_contDiffAt.2
    fun t => ?_⟩ <;> by_cases ht : t = 0
  · subst ht
    refine (continuousAt_const (y := (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr ?_
    filter_upwards [continuousAt_snd.eventually h0] with q hq
    rw [show χ q.2 = 0 from hq]
    module
  · exact continuousAt_const.add ((hχ.continuous.comp continuous_snd).continuousAt.smul
      ((hu.continuousOn.continuousAt (x := (a, t)) ((isOpen_univ.prod
        isOpen_compl_singleton).mem_nhds ⟨mem_univ _, ht⟩)).sub continuousAt_const))
  · subst ht
    refine (contDiffAt_const (c := (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with q hq
    rw [show χ q = 0 from hq]
    module
  · exact contDiffAt_const.add (hχ.contDiffAt.smul
      (((hu.contDiffOn a).contDiffAt (isOpen_compl_singleton.mem_nhds ht)).sub contDiffAt_const))

/-- **Filling in on the triangle.**  Let the structures `κ a` on the triangle be `i` for `a = a₀`
and stand still near the three corners.  Fields on the edges and at the corners that carry `i` to
them and fit together are the values of such a field on the triangle, which is invertible for `a`
near `a₀`. -/
theorem exists_triangleStructureFill {κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {u v m n c : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ} (hR : 1 ≤ R)
    (hκc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => κ q.1 q.2) (univ ×ˢ triangleStrip))
    (hκs : ∀ a, ContDiffOn ℝ ∞ (κ a) triangleStrip)
    (hκ : ∀ a, ∀ p ∈ triangleStrip, κ a p * κ a p = -1)
    (hκ₀ : ∀ p ∈ triangleStrip, κ a₀ p = Gauge.mulI d)
    (hκR : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, κ a (s, t) = κ a (s, -R) ∧
      κ a (s, -t) = κ a (s, R) ∧ κ a (cornerPoint (s, t)) = κ a (cornerPoint (s, -R)))
    (hu : IsMovingField a₀ (fun a t => κ a (0, t)) {0}ᶜ u)
    (hv : IsMovingField a₀ (fun a t => κ a (1, t)) univ v)
    (hm : IsMovingField a₀ (fun a s => κ a (s, -R)) (Icc 0 1) m)
    (hn : IsMovingField a₀ (fun a s => κ a (s, R)) (Icc 0 1) n)
    (hc : IsMovingField a₀ (fun a s => κ a (cornerPoint (s, -R))) (Icc 0 1) c)
    (hfit : ∀ a, ∀ t ≤ -R, (u a t = m a 0 ∧ v a t = m a 1) ∧
      (u a (-t) = n a 0 ∧ v a (-t) = n a 1) ∧
        u a (cornerPoint (0, t)).2 = c a 0 ∧ u a (cornerPoint (1, t)).2 = c a 1) :
    ∃ (R' : ℝ) (G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), R ≤ R' ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (univ ×ˢ triangleStrip) ∧
      (∀ a, ContDiffOn ℝ ∞ (G a) triangleStrip) ∧
      (∀ a, ∀ p ∈ triangleStrip, κ a p * G a p = G a p * Gauge.mulI d) ∧
      (∀ p ∈ triangleStrip, G a₀ p = 1) ∧
      (∀ a t, G a (1, t) = v a t ∧ (t ≠ 0 → G a (0, t) = u a t)) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G a (s, t) = m a s ∧ G a (s, -t) = n a s ∧
        G a (cornerPoint (s, t)) = c a s) ∧
      ∀ᶠ a in 𝓝 a₀, ∀ p ∈ triangleStrip, IsUnit (G a p) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε, hε2, hεR⟩ := exists_cornerCoordinate_lt R
  obtain ⟨R₁, hR₁⟩ := exists_forall_norm_cornerPoint_lt (show 0 < ε / 4 by linarith)
  obtain ⟨θ, hθs, hθm, hθ⟩ := exists_cornerAngle
  -- the weights
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 8, ε / 4, by linarith, by linarith⟩
  have hβ0 {p : ℝ × ℝ} (hp : ε / 2 ≤ ‖p‖) : β p = 0 := β.zero_of_le_dist (by simpa using hp)
  have hβ1 {p : ℝ × ℝ} (hp : ‖p‖ ≤ ε / 4) : β p = 1 := β.one_of_mem_closedBall (by simpa using hp)
  have hb0 {t : ℝ} (ht : ε / 4 ≤ |t|) : b t = 0 := b.zero_of_le_dist (by simpa using ht)
  obtain ⟨huc, hus⟩ := hu.cut (χ := fun t => 1 - b t) (contDiff_const.sub b.contDiff) (by
    filter_upwards [b.eventuallyEq_one] with t ht
    simp [ht])
  let E (a : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := β p • c a (θ p) +
    (1 - β p) • edgeFill R (fun t => 1 + (1 - b t) • (u a t - 1)) (v a) (m a) (n a) p
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hEc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => E q.1 q.2) (univ ×ˢ triangleStrip) := by
    have e {I : Set ℝ} {f : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g : ℝ × (ℝ × ℝ) → ℝ}
        (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (univ ×ˢ I))
        (hg : ContinuousOn g (univ ×ˢ triangleStrip)) (hgI : MapsTo g (univ ×ˢ triangleStrip) I) :
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 (g q)) (univ ×ˢ triangleStrip) :=
      hf.comp (continuousOn_fst.prodMk hg) fun q hq => ⟨mem_univ _, hgI hq⟩
    have hs : Continuous fun q : ℝ × (ℝ × ℝ) => endStep R q.2.2 :=
      (contDiff_endStep R).continuous.comp (by fun_prop)
    have hmn {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContinuousOn g (univ ×ˢ triangleStrip))
        (hgI : MapsTo g (univ ×ˢ triangleStrip) (Icc 0 1)) :
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (1 - endStep R q.2.2) • m q.1 (g q) +
          endStep R q.2.2 • n q.1 (g q)) (univ ×ˢ triangleStrip) :=
      ((continuous_const.sub hs).continuousOn.smul (e hm.continuousOn hg hgI)).add
        (hs.continuousOn.smul (e hn.continuousOn hg hgI))
    have hβc : Continuous fun q : ℝ × (ℝ × ℝ) => β q.2 := β.continuous.comp continuous_snd
    have h₁ : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 := by fun_prop
    have h₂ : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.2) (univ ×ˢ triangleStrip) := by fun_prop
    exact (hβc.continuousOn.smul (e hc.continuousOn (hθs.continuousOn.comp continuousOn_snd
      fun q hq => hq.2) fun q hq => hθm hq.2)).add ((continuous_const.sub hβc).continuousOn.smul
        (((hmn h₁.continuousOn fun q hq => hq.2.1.1).add
          ((continuous_const.sub h₁).continuousOn.smul
            ((huc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) (by fun_prop)).continuousOn.sub
              (hmn continuousOn_const fun _ _ => h0)))).add
          (h₁.continuousOn.smul ((e hv.continuousOn h₂ fun _ _ => mem_univ _).sub
            (hmn continuousOn_const fun _ _ => h1)))))
  have hEs (a : ℝ) : ContDiffOn ℝ ∞ (E a) triangleStrip := by
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => endStep R q.2 := (contDiff_endStep R).comp contDiff_snd
    have hmn {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgI : MapsTo g triangleStrip (Icc 0 1)) :
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (1 - endStep R q.2) • m a (g q) +
          endStep R q.2 • n a (g q)) triangleStrip :=
      ((contDiff_const.sub hs).contDiffOn.smul ((hm.contDiffOn a).comp hg.contDiffOn hgI)).add
        (hs.contDiffOn.smul ((hn.contDiffOn a).comp hg.contDiffOn hgI))
    exact (β.contDiff.contDiffOn.smul ((hc.contDiffOn a).comp hθs hθm)).add
      ((contDiff_const.sub β.contDiff).contDiffOn.smul
        (((hmn contDiff_fst fun q hq => hq.1.1).add
          ((contDiff_const.sub contDiff_fst).contDiffOn.smul
            (((hus a).comp contDiff_snd).contDiffOn.sub (hmn contDiff_const fun _ _ => h0)))).add
          (contDiff_fst.contDiffOn.smul (((hv.contDiffOn a).comp contDiff_snd.contDiffOn
            fun _ _ => mem_univ _).sub (hmn contDiff_const fun _ _ => h1)))))
  -- the values
  have hfill {a : ℝ} {p : ℝ × ℝ} (hp : ε / 2 ≤ ‖p‖) : E a p =
      edgeFill R (fun t => 1 + (1 - b t) • (u a t - 1)) (v a) (m a) (n a) p := by
    simp only [E, hβ0 hp]
    module
  have hu' {a t : ℝ} (ht : ε / 4 ≤ |t|) : 1 + (1 - b t) • (u a t - 1) = u a t := by
    rw [hb0 ht]
    module
  have hE1 (a t : ℝ) : E a (1, t) = v a t := by
    rw [hfill (le_trans (by simpa using by linarith) (norm_fst_le ((1 : ℝ), t)))]
    simp only [edgeFill]
    module
  have hcu (a : ℝ) {t : ℝ} (ht : t ≠ 0) (htε : |t| < ε) : c a (θ (0, t)) = u a t := by
    have hp := edge_mem_triangleStrip ht
    have hτ := hεR _ hp.1 (by simpa [Prod.norm_def] using htε)
    have e {i : ℝ} (h : (cornerCoordinate (0, t)).1 = i) :
        (cornerPoint (i, (cornerCoordinate (0, t)).2)).2 = t :=
      h ▸ congrArg Prod.snd (cornerPoint_cornerCoordinate hp.1 hp.2)
    rw [hθ _ hp.1 (by norm_num)]
    rcases lt_or_gt_of_ne ht with h | h
    · have e' := (cornerCoordinate_edge (t := t)).2 h
      rw [e', ← (hfit a _ hτ.le).2.2.2, e e']
    · have e' := (cornerCoordinate_edge (t := t)).1 h
      rw [e', ← (hfit a _ hτ.le).2.2.1, e e']
  have hE0 (a : ℝ) {t : ℝ} (ht : t ≠ 0) : E a (0, t) = u a t := by
    have hn : ‖((0 : ℝ), t)‖ = |t| := by simp [Prod.norm_def]
    have e : edgeFill R (fun t => 1 + (1 - b t) • (u a t - 1)) (v a) (m a) (n a) (0, t) =
        1 + (1 - b t) • (u a t - 1) := by
      simp only [edgeFill]
      module
    rcases le_or_gt (ε / 2) |t| with h | h
    · rw [hfill (hn ▸ h), e, hu' (by linarith)]
    · simp only [E, hcu a ht (by linarith), e]
      rcases le_or_gt (ε / 4) |t| with h' | h'
      · rw [hu' h']
        module
      · rw [hβ1 (hn ▸ h'.le)]
        module
  have hEm (a s t : ℝ) (ht : t ≤ -R) : E a (s, t) = m a s ∧ E a (s, -t) = n a s := by
    have ht' : 1 ≤ |t| := le_abs.2 (Or.inr (by linarith))
    have hn (t : ℝ) : |t| ≤ ‖(s, t)‖ := norm_snd_le (s, t)
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, -⟩ := hfit a t ht
    constructor
    · rw [hfill (by linarith [hn t])]
      simp only [edgeFill, endStep_of_le hR0 ht, h₂]
      rw [hu' (by linarith), h₁]
      module
    · rw [hfill (by linarith [hn (-t), abs_neg t])]
      simp only [edgeFill, endStep_of_ge hR0 (show R ≤ -t by linarith), h₄]
      rw [hu' (by linarith [abs_neg t]), h₃]
      module
  have hEc' (a : ℝ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t < 0) (ht₁ : t ≤ -R₁) :
      E a (cornerPoint (s, t)) = c a s := by
    have hn := hR₁ (s, t) ht₁
    have h₁ := (le_abs_self _).trans (norm_fst_le (cornerPoint (s, t)))
    have e : θ (cornerPoint (s, t)) = s := by
      rw [hθ _ (cornerPoint_mem (q := (s, t)) ⟨hs, mem_univ _⟩ ht).1 (by linarith),
        cornerCoordinate_cornerPoint ht hs]
    simp only [E]
    rw [hβ1 hn.le, e]
    module
  -- the part that intertwines
  let G (a : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := intertwinePart (κ a p) (E a p)
  have hGc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (univ ×ˢ triangleStrip) :=
    (hEc.sub ((hκc.mul hEc).mul continuousOn_const)).const_smul (1 / 2 : ℝ)
  have hG₀ : ∀ p ∈ triangleStrip, G a₀ p = 1 := fun p hp => by
    have e (t : ℝ) : 1 + (1 - b t) • (u a₀ t - 1) = 1 := by
      by_cases ht : t = 0
      · rw [ht, b.eventuallyEq_one.self_of_nhds, Pi.one_apply]
        module
      · rw [hu.eq_one t ht, sub_self, smul_zero, add_zero]
    have e' : E a₀ p = 1 := by
      simp only [E, edgeFill, hc.eq_one _ (hθm hp), hm.eq_one _ hp.1.1, hn.eq_one _ hp.1.1,
        hm.eq_one 0 h0, hm.eq_one 1 h1, hn.eq_one 0 h0, hn.eq_one 1 h1, hv.eq_one _ (mem_univ _)]
      rw [e]
      module
    simp only [G, e', hκ₀ p hp]
    exact intertwinePart_eq_self (by rw [mul_one, one_mul])
  have hGR (a : ℝ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ -max R R₁) : G a (s, t) = m a s ∧
      G a (s, -t) = n a s ∧ G a (cornerPoint (s, t)) = c a s := by
    have htR : t ≤ -R := ht.trans (neg_le_neg (le_max_left _ _))
    obtain ⟨k₁, k₂, k₃⟩ := hκR a s hs t htR
    refine ⟨?_, ?_, ?_⟩ <;> simp only [G]
    · rw [(hEm a s t htR).1, k₁, intertwinePart_eq_self (hm.map_mulI a s hs)]
    · rw [(hEm a s t htR).2, k₂, intertwinePart_eq_self (hn.map_mulI a s hs)]
    · rw [hEc' a hs (by linarith) (ht.trans (neg_le_neg (le_max_right _ _))), k₃,
        intertwinePart_eq_self (hc.map_mulI a s hs)]
  refine ⟨max R R₁, G, le_max_left _ _, hGc, fun a => ((hEs a).sub (((hκs a).mul (hEs a)).mul
    contDiffOn_const)).const_smul _, fun a p hp => mul_intertwinePart (hκ a p hp) _, hG₀,
      fun a t => ⟨?_, fun ht => ?_⟩, fun a s hs t ht => hGR a hs ht, ?_⟩
  · simp only [G, hE1]
    exact intertwinePart_eq_self (hv.map_mulI a t (mem_univ t))
  · simp only [G, hE0 a ht]
    exact intertwinePart_eq_self (hu.map_mulI a t ht)
  -- it is invertible on a compact part, which sees all values
  set R' := max R R₁
  have hR' : 1 ≤ R' := hR.trans (le_max_left _ _)
  obtain ⟨δ, hδ, hδ2, hδR⟩ := exists_cornerCoordinate_lt R'
  let C : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R') R') ∩ {p | δ ≤ ‖p‖} ∪
    cornerPoint '' (Icc (0 : ℝ) 1 ×ˢ {-R'})
  have hC : IsCompact C := ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)).union
      ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
        (contDiffOn_cornerPoint.continuousOn.mono fun q hq => by
          have : q.2 = -R' := hq.2
          show q.2 < 0
          linarith))
  have hCs : C ⊆ triangleStrip := by
    rintro p (⟨hp, hp'⟩ | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩)
    · exact ⟨⟨hp.1, mem_univ _⟩, fun h => by
        have : δ ≤ ‖p‖ := hp'
        rw [mem_singleton_iff.1 h, norm_zero] at this
        linarith⟩
    · obtain rfl : t = -R' := ht
      exact (cornerPoint_mem (q := (s, -R')) ⟨hs, mem_univ _⟩ (by show -R' < 0; linarith)).1
  have key : ∀ᶠ a in 𝓝 a₀, ∀ p ∈ C, p ∈ triangleStrip → IsUnit (G a p) := by
    refine hC.eventually_forall_of_forall_eventually fun p hp => ?_
    have := (hGc (a₀, p) ⟨mem_univ _, hCs hp⟩).eventually_mem (Units.isOpen.mem_nhds
      (show IsUnit (G a₀ p) from (hG₀ p (hCs hp)) ▸ isUnit_one))
    filter_upwards [eventually_nhdsWithin_iff.1 this] with q hq hq'
    exact hq ⟨mem_univ _, hq'⟩
  filter_upwards [key] with a ha
  replace ha : ∀ p ∈ C, IsUnit (G a p) := fun p hp => ha p hp (hCs hp)
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (-R') R') (hδ : δ ≤ ‖(s, t)‖) :
      (s, t) ∈ C := Or.inl ⟨⟨hs, ht⟩, hδ⟩
  rintro ⟨s, t⟩ hp
  have hs : s ∈ Icc (0 : ℝ) 1 := hp.1.1
  have hn (t : ℝ) : |t| ≤ ‖(s, t)‖ := norm_snd_le (s, t)
  rcases lt_or_ge ‖(s, t)‖ δ with h | h
  · have hτ := hδR _ hp h
    have hs' : s < 1 / 2 := by linarith [(le_abs_self s).trans (norm_fst_le (s, t))]
    have hq := (cornerCoordinate_mem hp hs').1.1
    rw [← cornerPoint_cornerCoordinate hp hs', ← Prod.mk.eta (p := cornerCoordinate (s, t)),
      (hGR a hq hτ.le).2.2, ← (hGR a hq le_rfl).2.2]
    exact ha _ (Or.inr (mem_image_of_mem _ ⟨hq, mem_singleton _⟩))
  rcases le_total t (-R') with h' | h'
  · rw [(hGR a hs h').1, ← (hGR a hs le_rfl).1]
    exact ha _ (hmem s hs ⟨le_rfl, by linarith⟩ (by linarith [hn (-R'), neg_le_abs (-R')]))
  rcases le_total R' t with h'' | h''
  · rw [← neg_neg t, (hGR a hs (neg_le_neg h'')).2.1, ← (hGR a hs le_rfl).2.1, neg_neg]
    exact ha _ (hmem s hs ⟨by linarith, le_rfl⟩ (by linarith [hn R', le_abs_self R']))
  · exact ha _ (hmem s hs ⟨h', h''⟩ h)

end RefinedNotions
