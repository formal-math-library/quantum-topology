import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists

/-!
# Band sums that depend on a parameter

The band sums of a smooth family of band data by fixed caps form a smooth family of curves, so the
sum links at the ends of the family are isotopic. A map of space carries the band sum of one band
to that of another when it carries the curves, their fields and the band.

## Main results

* `Canon.contDiff_bandSplice_family`: spliced families are smooth.
* `Canon.Skein.Slide.SlideData.isIsotopicVia_of_family`: the sum links along a family are
  isotopic.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Applying a map to a spliced curve splices the images of the pieces. -/
lemma apply_bandSplice {X Y : Type*} (g : X → Y) (a b c d : ℝ → X) (t : ℝ) :
    g (bandSplice a b c d t) =
      bandSplice (fun u => g (a u)) (fun u => g (b u)) (fun u => g (c u)) (fun u => g (d u)) t := by
  simp only [bandSplice, periodicContinuation, spliceRaw, apply_ite g]

section

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Spliced families of curves depend smoothly on the parameter and the time together. -/
theorem contDiff_bandSplice_family {a b c d : P → ℝ → F}
    (h : ∀ p, AreSpliceable (a p) (b p) (c p) (d p)) (ha : ContDiff ℝ ∞ (uncurry a))
    (hb : ContDiff ℝ ∞ (uncurry b)) (hc : ContDiff ℝ ∞ (uncurry c))
    (hd : ContDiff ℝ ∞ (uncurry d)) :
    ContDiff ℝ ∞ (uncurry fun p => bandSplice (a p) (b p) (c p) (d p)) := by
  have hpt : AreSpliceable (flip a) (flip b) (flip c) (flip d) :=
    ⟨fun u => funext fun p => (h p).periodic_left u,
      fun u => funext fun p => (h p).periodic_right u,
      fun u hu => funext fun p => (h p).left_cap u hu,
      fun u hu => funext fun p => (h p).cap_right u hu,
      fun u hu => funext fun p => (h p).right_cap u hu,
      fun u hu => funext fun p => (h p).cap_left u hu⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have aux : ∀ {f : P → ℝ → F} {lo hi off u : ℝ}, ContDiff ℝ ∞ (uncurry f) →
      IsSpliceGerm (bandSplice (flip a) (flip b) (flip c) (flip d)) (flip f) lo hi off z.2 u →
        ContDiffAt ℝ ∞ (uncurry fun p => bandSplice (a p) (b p) (c p) (d p)) z := by
    intro f lo hi off u hf hg
    have hlin : ContDiff ℝ ∞ fun y : P × ℝ => (y.1, u + 15 / 8 * (y.2 - z.2)) :=
      contDiff_fst.prodMk
        (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const)))
    refine (hf.comp hlin).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hg.2.2] with y hy
    exact (apply_bandSplice (fun G : P → F => G y.1) _ _ _ _ y.2).symm.trans (congrFun hy y.1)
  rcases bandSplice_cases hpt z.2 with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  exacts [aux ha hu, aux hc hu, aux hb hu, aux hd hu]

end

namespace Skein.Slide.SlideData

open SpatialFramedLink

variable {S S' : Set E3} {c d : ℝ → E3}

/-- A map carries a band sum with its field to the band sum of the images. -/
lemma map_sumBand (D : SlideData S) (D' : SlideData S') (g : E3 × E3 → E3 × E3)
    (ha : ∀ u, g (D.a u, D.va u) = (D'.a u, D'.va u))
    (hb : ∀ u, g (D.b u, D.vb u) = (D'.b u, D'.vb u))
    (hc : ∀ u ∈ Icc (0 : ℝ) (1 / 16),
      g (D.φ (c u), chartVertical D.φ (c u)) = (D'.φ (c u), chartVertical D'.φ (c u)))
    (hd : ∀ u ∈ Icc (0 : ℝ) (1 / 16),
      g (D.φ (-d u), chartVertical D.φ (-d u)) = (D'.φ (-d u), chartVertical D'.φ (-d u)))
    (t : ℝ) : g (D.sumCurve c d t, D.sumFraming c d t) =
      (D'.sumCurve c d t, D'.sumFraming c d t) := by
  show g (D.sumBand c d t) = D'.sumBand c d t
  have ht := toIcoMod_mem_Ico one_pos (0 : ℝ) t
  simp only [zero_add, mem_Ico] at ht
  simp only [sumBand, bandSplice, periodicContinuation, spliceRaw]
  split_ifs with h₁ h₂ h₃
  · exact ha _
  · exact hc _ ⟨by linarith, by linarith⟩
  · exact hb _
  · exact hd _ ⟨by linarith, by linarith [ht.2]⟩

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

/-- The sum links at two parameters of a smooth family of band data are isotopic. -/
theorem isIsotopicVia_of_family (D : ℝ → SlideData S) (hc : IsBandCap c) (hd : IsBandCap d)
    (hφ : ContDiff ℝ ∞ (uncurry fun u => (D u).φ)) (ha : ContDiff ℝ ∞ (uncurry fun u => (D u).a))
    (hb : ContDiff ℝ ∞ (uncurry fun u => (D u).b))
    (hva : ContDiff ℝ ∞ (uncurry fun u => (D u).va))
    (hvb : ContDiff ℝ ∞ (uncurry fun u => (D u).vb)) (hw : ContDiff ℝ ∞ fun u => (D u).width)
    (hspec : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S)
    {M₀ M₁ : SpatialFramedLink} {e₀ : Fin L.numComponents ≃ Fin M₀.numComponents}
    {e₁ : Fin L.numComponents ≃ Fin M₁.numComponents} (h₀ : (D 0).IsSumLink L i j c d M₀ e₀)
    (h₁ : (D 1).IsSumLink L i j c d M₁ e₁) : M₀.IsIsotopicVia M₁ (e₀.symm.trans e₁) := by
  classical
  -- the band sums as one family
  have hvert : ∀ {γ : ℝ → E3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞
      (uncurry fun u x => ((D u).φ (γ x), chartVertical (D u).φ (γ x))) := fun {γ} hγ => by
    refine (hφ.comp (contDiff_fst.prodMk (hγ.comp contDiff_snd))).prodMk ?_
    have e : (fun p : ℝ × ℝ => chartVertical (D p.1).φ (γ p.2)) = fun p =>
        fderiv ℝ (uncurry fun u => (D u).φ) (p.1, γ p.2) (0, EuclideanSpace.single 2 1) := by
      funext p
      exact DFunLike.congr_fun ((hφ.differentiable (by simp) _).hasFDerivAt.comp (γ p.2)
        (hasFDerivAt_prodMk_right p.1 (γ p.2))).fderiv _
    rw [show (fun p : ℝ × ℝ => chartVertical (D p.1).φ (γ p.2)) = _ from e]
    exact ((hφ.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.prodMk (hγ.comp contDiff_snd))).clm_apply contDiff_const
  have hsum : ContDiff ℝ ∞ (uncurry fun u => (D u).sumBand c d) :=
    contDiff_bandSplice_family (fun u => (D u).areSpliceable hc hd) (ha.prodMk hva)
      (hb.prodMk hvb) (hvert hc.contDiff) (hvert hd.contDiff.neg)
  let H : Fin L.numComponents → ℝ → ℝ → E3 := fun k u t =>
    if k = i then (D u).sumCurve c d t
    else if k = j then (D u).b t - (D u).width • (D u).vb t else L.curve k t
  let W : Fin L.numComponents → ℝ → ℝ → E3 := fun k u t =>
    if k = i then (D u).sumFraming c d t else if k = j then (D u).vb t else L.framing k t
  have hji : j ≠ i := h₀.ne.symm
  have hHi : ∀ u, H i u = (D u).sumCurve c d := fun u => funext fun t => if_pos rfl
  have hHj : ∀ u, H j u = fun t => (D u).b t - (D u).width • (D u).vb t := fun u =>
    funext fun t => by simp [H, hji]
  have hHk : ∀ {k}, k ≠ i → k ≠ j → ∀ u, H k u = L.curve k := fun hi hj u =>
    funext fun t => by simp [H, hi, hj]
  have hWi : ∀ u, W i u = (D u).sumFraming c d := fun u => funext fun t => if_pos rfl
  have hWj : ∀ u, W j u = (D u).vb := fun u => funext fun t => by simp [W, hji]
  have hWk : ∀ {k}, k ≠ i → k ≠ j → ∀ u, W k u = L.framing k := fun hi hj u =>
    funext fun t => by simp [W, hi, hj]
  have over : ∀ u, (D u).width ∈ Ioc 0 (D u).width := fun u => right_mem_Ioc.2 (D u).width_pos
  have overI : ∀ u, (D u).width ∈ Icc 0 (D u).width := fun u => Ioc_subset_Icc_self (over u)
  have cases3 : ∀ k : Fin L.numComponents, k = i ∨ k = j ∨ (k ≠ i ∧ k ≠ j) := fun k => by tauto
  refine SpatialFramedLink.isIsotopicVia_of_family (e₀.symm.trans e₁)
    (H := fun k => H (e₀.symm k)) (W := fun k => W (e₀.symm k)) (fun k => ?_) (fun k => ?_)
    (fun k u t => ?_) (fun k u t => ?_) (fun u k l s t e => ?_) (fun k u => ?_)
    (fun k => ?_) (fun k => ?_) (fun k => ?_) fun k => ?_
  · rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, show H i = fun u => (D u).sumCurve c d from funext hHi]; exact hsum.fst
    · rw [h, show H j = fun u t => (D u).b t - (D u).width • (D u).vb t from funext hHj]
      exact hb.sub ((hw.comp contDiff_fst).smul hvb)
    · rw [show H (e₀.symm k) = fun _ => L.curve (e₀.symm k) from funext (hHk hi hj)]
      exact (L.smooth _).comp contDiff_snd
  · rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, show W i = fun u => (D u).sumFraming c d from funext hWi]; exact hsum.snd
    · rw [h, show W j = fun u => (D u).vb from funext hWj]; exact hvb
    · rw [show W (e₀.symm k) = fun _ => L.framing (e₀.symm k) from funext (hWk hi hj)]
      exact (L.isFraming _).smooth.comp contDiff_snd
  · rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · simp only [h, hHi]; exact (D u).periodic_sumCurve t
    · simp only [h, hHj, (D u).periodic_b t, (D u).periodic_vb t]
    · simp only [hHk hi hj]; exact L.periodic _ t
  · rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · simp only [h, hHi]; exact ((D u).linearIndependent_sum hc hd t).ne_zero 0
    · simp only [h, hHj]; exact ((D u).independent_b _ (overI u) t).ne_zero 0
    · simp only [hHk hi hj]; exact L.deriv_ne_zero _ t
  · suffices h : e₀.symm k = e₀.symm l ∧ ∃ m : ℤ, t = s + m from ⟨e₀.symm.injective h.1, h.2⟩
    rcases cases3 (e₀.symm k) with hk | hk | ⟨hki, hkj⟩ <;>
      rcases cases3 (e₀.symm l) with hl | hl | ⟨hli, hlj⟩
    · simp only [hk, hl, hHi] at e
      exact ⟨hk.trans hl.symm, (D u).sumCurve_eq_imp hc hd s t e⟩
    · simp only [hk, hl, hHi, hHj] at e
      exact ((D u).sumCurve_ne_annulus hc hd (over u) s t e).elim
    · simp only [hk, hHi, hHk hli hlj] at e
      exact ((D u).sumCurve_notMem hc hd s (e ▸ hspec _ hli hlj (mem_range_self t))).elim
    · simp only [hk, hl, hHi, hHj] at e
      exact ((D u).sumCurve_ne_annulus hc hd (over u) t s e.symm).elim
    · simp only [hk, hl, hHj] at e
      exact ⟨hk.trans hl.symm, ((D u).injective_annulus _ (overI u) _ (overI u) s t e).2⟩
    · simp only [hk, hHj, hHk hli hlj] at e
      exact ((D u).spectators_annulus _ (overI u) s
        (e ▸ hspec _ hli hlj (mem_range_self t))).elim
    · simp only [hl, hHi, hHk hki hkj] at e
      exact ((D u).sumCurve_notMem hc hd t (e ▸ hspec _ hki hkj (mem_range_self s))).elim
    · simp only [hl, hHj, hHk hki hkj] at e
      exact ((D u).spectators_annulus _ (overI u) t
        (e ▸ hspec _ hki hkj (mem_range_self s))).elim
    · simp only [hHk hki hkj, hHk hli hlj] at e
      exact L.eq_imp _ _ s t e
  · rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · simp only [h, hHi, hWi]
      exact ⟨(D u).contDiff_sumFraming hc hd, (D u).periodic_sumFraming, fun t a he =>
        (LinearIndependent.pair_iff' (((D u).linearIndependent_sum hc hd t).ne_zero 0)).1
          ((D u).linearIndependent_sum hc hd t) a he.symm⟩
    · simp only [h, hHj, hWj]
      exact ⟨(D u).smooth_vb, (D u).periodic_vb, fun t a he =>
        (LinearIndependent.pair_iff' (((D u).independent_b _ (overI u) t).ne_zero 0)).1
          ((D u).independent_b _ (overI u) t) a he.symm⟩
    · simp only [hHk hi hj, hWk hi hj]; exact L.isFraming _
  · conv_rhs => rw [← e₀.apply_symm_apply k]
    rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, hHi, h₀.curve_sum]
    · rw [h, hHj, h₀.curve_over]
    · rw [hHk hi hj, h₀.curve_of_ne _ hi hj]
  · conv_rhs => rw [← e₀.apply_symm_apply k]
    rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, hWi, h₀.framing_sum]
    · rw [h, hWj, h₀.framing_over]
    · rw [hWk hi hj, h₀.framing_of_ne _ hi hj]
  · rw [Equiv.trans_apply]
    rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, hHi, h₁.curve_sum]
    · rw [h, hHj, h₁.curve_over]
    · rw [hHk hi hj, h₁.curve_of_ne _ hi hj]
  · rw [Equiv.trans_apply]
    rcases cases3 (e₀.symm k) with h | h | ⟨hi, hj⟩
    · rw [h, hWi, h₁.framing_sum]
    · rw [h, hWj, h₁.framing_over]
    · rw [hWk hi hj, h₁.framing_of_ne _ hi hj]

end Skein.Slide.SlideData

end Canon
