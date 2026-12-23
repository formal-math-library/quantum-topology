/-
Clocks that show the same time for two sequences of solutions.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldClock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowClock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Equal clocks

The clocks of a holomorphic disc are means over the pages of a plug. The curvature of a solution
gives the same means of its zeros. So if two sequences of solutions have the same means, then the
clocks show the same time on the pages of both limits.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.curvatureMean_pageField`: means in the frame of the plug.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.integral_clock_eq`: the clocks.
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- **Means of the curvature over the pages**, read in a frame that agrees with that of the plug off
the set `A`. -/
theorem PlugField.curvatureMean_pageField (F : PlugField o ι a b c thin T L) (hA : IsClosed A)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (heA : ∀ k, ∀ x ∉ A, e k x = F.frame k x) {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ∀ x, direction he v x ⬝ᵥ direction he v x = 1) {h : PageFunction c}
    (hh : ∀ x ∈ A, F.pageField h x = 0) (ρ : ℝ → ℝ) (z : ℝ → MonopoleFloer.Field M) :
    curvatureMean he v ρ (F.pageField h) z = ∫ t, ρ t *
      F.curvature (fun x => F.vector (direction he v x) x) h.1 (z t) := by
  have h1 : IsSameOn he F.isFrame v (fun y => F.vector (direction he v y) y) F.field F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy k => heA k y hy, fun y _ => (direction_sum_smul F.isFrame
      (by simpa only [dotProduct, ← sq] using hv y)).symm, fun _ _ => rfl⟩
  refine integral_congr_ae (.of_forall fun t => congrArg (ρ t * ·) ?_)
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Aᶜ)
    fun y hy => by rw [hh y (not_not.1 hy), zero_dotProduct]).symm.trans (Eq.trans ?_
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Aᶜ) fun y hy => by
        have h2 := hh y (not_not.1 hy)
        rw [PlugField.pageField] at h2
        rw [← smul_eq_mul, ← smul_dotProduct, h2, zero_dotProduct]))
  rw [h1.restrict_eq subset_rfl]
  refine setIntegral_congr_fun hA.isOpen_compl.measurableSet fun y hy => ?_
  change F.pageField h y ⬝ᵥ _ = _ * (_ ⬝ᵥ MonopoleFloer.starCurvature F.isFrame _ (z t).1 y)
  rw [PlugField.pageField, smul_dotProduct, smul_eq_mul,
    ← funext fun k => h1.starCurvature_eq hy (z t).1 k]

variable [T2Space M] [RiemannSurface S] {ε μ D : ℝ} {P P' : PathSequence o} {N N' : ℂ → S → ℕ∞}
  {B B' E E' : ℂ → ℂ → ℕ∞}

open Classical in
/-- **Clocks for one field**: if the curvatures of two sequences of solutions have the same mean,
and the pages of the limit of one of them are those of the disc `q`, then a clock of the disc shows
the same time for the other. -/
theorem HasFieldLimit.integral_clock_eq (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E)
    (h' : IsFieldSequence F A ε D P') (hL' : HasFieldLimit P' F ε N' B' E')
    (hd : P'.direction = P.direction) (hε : ε ∈ Ioo 0 (1 / 4)) (hμ : 0 < μ)
    {U q : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0,
      N ζ p = (points (U ζ)).count p ∧ N' ζ p = (points (narrowDisc ε μ q ζ)).count p)
    (C : StripClock q (c.symm '' closedBall 0 1)) {l : ℝ} (hl : l = 1 - 2 * ε + 2 * μ)
    (hC : ∀ x ∈ tsupport C.re, l * x + (ε - μ) ∈ Ioo ε (1 - ε)) {f : PageFunction c}
    (hf : ∀ p s, f.1 (p, s) = -l⁻¹ ^ 2 * C.re ((2 - s - ε + μ) / l) * C.weight p)
    (hP : ∀ n,
      ∫ t, C.im (t / l) * F.curvature (fun x => F.vector (P.direction x) x) f.1 (P.path n t) =
      ∫ t, C.im (t / l) * F.curvature (fun x => F.vector (P.direction x) x) f.1 (P'.path n t)) :
    ∫ ζ : ℂ, C.re ζ.re * C.im ζ.im *
        ((points (U ((l : ℝ) * ζ + (ε - μ : ℝ)))).map C.weight).sum =
      ∫ ζ : ℂ, C.re ζ.re * C.im ζ.im * ((points (q ζ)).map C.weight).sum := by
  have hl0 : 0 < l := by linarith [hε.2]
  have h1 := hL.integral_eq hD h h' hL' hd hε.1 hU f.2.1 f.2.2.1 (ρ := fun t => C.im (t / l))
    ?_ (C.isStripClock.contDiff_im.comp (contDiff_id.div_const l)) ?_ hP
  · have h2 (U : ℂ → SymmetricProductSpace S g) (ζ : ℂ) :
        ((points (U ζ)).map fun p => f.1 (p, 2 - ζ.re)).sum = ((points (U ζ)).map fun s =>
          -l⁻¹ ^ 2 * C.re ((ζ.re - (ε - μ)) / l) * C.weight s).sum := by
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => ?_)
      rw [hf]
      congr 4
      ring
    have h3 (x : ℝ) (hx : C.re x ≠ 0) := hC x (subset_tsupport _ hx)
    simp only [h2] at h1
    rw [integral_narrow_clock hl0 h3, integral_narrow_clock hl0 h3, neg_inj] at h1
    simp only [ofReal_sub] at h1 ⊢
    refine h1.trans (integral_congr_ae (.of_forall fun ζ => ?_))
    have h4 : narrowDisc ε μ q (l * ζ + (ε - μ)) = q ζ := by
      have h5 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne'
      refine congrArg q ?_
      rw [← hl, ofReal_sub, add_sub_cancel_right, mul_div_cancel_left₀ _ h5]
    simp only [h4]
  · have h2 : IsClosed {p : S × ℝ | p.1 ∈ tsupport C.weight ∧
        (2 - p.2 - ε + μ) / l ∈ tsupport C.re} :=
      ((isClosed_tsupport _).preimage continuous_fst).inter
        ((isClosed_tsupport _).preimage (by fun_prop))
    refine (closure_minimal (fun p hp => ?_) h2).trans fun p hp => ?_
    · have h3 : f.1 p ≠ 0 := hp
      rw [← Prod.mk.eta (p := p), hf] at h3
      exact ⟨subset_tsupport _ (right_ne_zero_of_mul h3),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h3))⟩
    · have h3 := hC _ hp.2
      rw [mul_div_cancel₀ _ hl0.ne'] at h3
      exact ⟨fun h4 => (C.tsupport_subset_diff hp.1).2 h4, by linarith [h3.2], by linarith [h3.1]⟩
  · exact C.isStripClock.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulRight₀ l⁻¹ (by positivity))

end SeibergWitten.HeegaardPlug
