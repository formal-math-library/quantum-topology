/-
Two discs in lenses along whose edges the frames point have equal signs.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.LensSigns

/-!
# Signs of discs in lenses along whose edges the frames point

A disc in a lens moves one point of a tuple along an arc of one of the two circles.  When the frames
of the two tori are multiples of the velocities of the circles along the disc and point along this
arc, the sign of the disc depends only on the angles of the frames at the two ends.

## Main definitions and results

* `RefinedNotions.SignedNaturality.IsFramedLens`: a lens with such frames.
* `RefinedNotions.SignedNaturality.IsFramedLens.eq_sign`: the signs of discs in two lenses.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FarFloer.Signs
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- An angle that goes from one end of an arc of the circle to the other along the arc grows at some
time if the second end is the larger one. -/
theorem exists_pos_deriv_of_arc {Θ w : ℝ → ℝ} (hd : ∀ t, HasDerivAt Θ (w t) t) {θ θ' : ℝ}
    (hlt : θ < θ') (hlt' : θ' < θ + 2 * π)
    (hbot : Tendsto (fun t => Circle.exp (Θ t)) atBot (𝓝 (Circle.exp θ)))
    (htop : Tendsto (fun t => Circle.exp (Θ t)) atTop (𝓝 (Circle.exp θ')))
    (harc : ∀ t, Circle.exp (Θ t) ∈ Circle.exp '' Icc θ θ') : ∃ t, 0 < w t := by
  have hc : Continuous Θ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  obtain ⟨a, ha, hta⟩ := exists_tendsto_lift (fun s hs => by
    obtain ⟨T, hT⟩ := mem_atBot_sets.1 hs
    exact ⟨Iic T, Iic_mem_atBot T, hT, isPreconnected_Iic⟩) hc hbot
  obtain ⟨b, hb, htb⟩ := exists_tendsto_lift (fun s hs => by
    obtain ⟨T, hT⟩ := mem_atTop_sets.1 hs
    exact ⟨Ici T, Ici_mem_atTop T, hT, isPreconnected_Ici⟩) hc htop
  refine exists_pos_speed hd hta htb (not_le.1 fun hba => ?_)
  have hne : b ≠ a := fun he => hlt.ne (eq_of_circleExp_eq (by rw [← ha, ← hb, he]) (by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    linarith))
  -- just before the first end the angle would leave the arc
  obtain ⟨ε, hε, h⟩ := exists_between (lt_min (sub_pos.2 (lt_of_le_of_ne hba hne))
    (show 0 < θ + 2 * π - θ' by linarith))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc
    (htb.eventually_le_const (by linarith : b < a - ε)).exists
    (hta.eventually_const_le (by linarith : a - ε < a)).exists
  obtain ⟨s, hs, hst⟩ := harc t
  have h3 : Circle.exp s = Circle.exp (θ - ε) := by
    rw [hst, ht, Circle.exp_sub, Circle.exp_sub, ha]
  have h4 := eq_of_circleExp_eq h3 (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  linarith [hs.1]

/-- A path along an arc of the circle from one end to the other has the direction of the arc at some
time. -/
theorem exists_speed_of_arc {P : ℝ → Circle} {w : ℝ → ℝ} (h : HasAngularSpeed P w) {θ θ' : ℝ}
    (hne : θ ≠ θ') (hshort : |θ' - θ| < 2 * π) (hbot : Tendsto P atBot (𝓝 (Circle.exp θ)))
    (htop : Tendsto P atTop (𝓝 (Circle.exp θ'))) (harc : ∀ t, P t ∈ Circle.exp '' uIcc θ θ') :
    ∃ t, 0 < (θ' - θ) * w t := by
  obtain ⟨Θ, hΘ, hd⟩ := h.exists_lift
  obtain rfl : (fun t => Circle.exp (Θ t)) = P := funext hΘ
  obtain ⟨h1, h2⟩ := abs_lt.1 hshort
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht⟩ := exists_pos_deriv_of_arc hd hlt (by linarith) hbot htop fun t =>
      uIcc_of_le hlt.le ▸ harc t
    exact ⟨t, mul_pos (sub_pos.2 hlt) ht⟩
  · obtain ⟨t, ht⟩ := exists_pos_deriv_of_arc (fun t => (hd t).neg) (neg_lt_neg hlt) (by linarith)
      (by simpa [Circle.exp_neg] using hbot.inv) (by simpa [Circle.exp_neg] using htop.inv)
      fun t => by
        obtain ⟨s, hs, hst⟩ := harc t
        rw [uIcc_of_ge hlt.le] at hs
        exact ⟨-s, ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩, by
          simp [Circle.exp_neg, hst]⟩
    exact ⟨t, by nlinarith⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {T T' : Set (SymmetricProductSpace S d)} {F : FramedTori (d := d) T T'}
  {a b a' b' : Fin d → Circle → S} {i : Fin d} {C C' : Fin d → Set S} {θ θ' η η' : ℝ}

variable (F a b i C) in
/-- A lens of the circles `a i` and `b i` in which a disc from `x` to `y` moves one point, and
frames of the two tori that are multiples of the velocities of the circles there.  On `b i` the lens
lies on an arc from the angle `θ` at `x` to `θ'` at `y`, and the frame points along it. -/
structure IsFramedLens (x y : SymmetricProductSpace S d) (θ θ' : ℝ) : Prop where
  /-- The lens and the points that stay fixed. -/
  isLensBox : IsLensBox a b i C
  /-- The first torus. -/
  lower : torus (range ∘ a) = T
  /-- The second torus. -/
  upper : torus (range ∘ b) = T'
  lower_isCurveFamily : IsCurveFamily a
  upper_isCurveFamily : IsCurveFamily b
  upper_smooth : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t)
  /-- The first end of the disc. -/
  left_mem : x ∈ boxSet C
  /-- The second end of the disc. -/
  right_mem : y ∈ boxSet C
  /-- The frames of the first torus are multiples of the velocities. -/
  lower_frame : ∃ μ : Fin d → Circle → ℝ, ∀ σ, (∀ k, a k (σ k) ∈ C k) → ∀ v,
    F.frameα (SymmetricProductSpace.mk fun k => a k (σ k)) v =
      torusVector SymmetricProductSpace.mk a σ fun k => μ k (σ k) * v k
  /-- The frames of the second torus are multiples of the velocities, along the arc in the lens. -/
  upper_frame : ∃ ν : Fin d → Circle → ℝ, (∀ s, b i s ∈ C i → 0 < (θ' - θ) * ν i s) ∧
    ∀ σ, (∀ k, b k (σ k) ∈ C k) → ∀ v,
      F.frameβ (SymmetricProductSpace.mk fun k => b k (σ k)) v =
        torusVector SymmetricProductSpace.mk b σ fun k => ν k (σ k) * v k
  /-- The parameter at the first end. -/
  left : torusParam b x i = Circle.exp θ
  /-- The parameter at the second end. -/
  right : torusParam b y i = Circle.exp θ'
  /-- The lens meets the second circle in the arc between these parameters. -/
  arc : ∀ s, b i s ∈ C i → s ∈ Circle.exp '' uIcc θ θ'
  /-- The arc is not the whole circle. -/
  short : |θ' - θ| < 2 * π

variable {x y x' y' : ↥(T ∩ T')} {φ : WhitneyClass T T' (x : SymmetricProductSpace S d) y}
  {φ' : WhitneyClass T T' (x' : SymmetricProductSpace S d) y'}
  {O O' : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The sign of a disc in a lens is that of a diagonal potential with a solution whose value on the
edge is positive. -/
theorem IsFramedLens.exists_solution (h : IsFramedLens F a b i C x y θ θ')
    (hsys : IsSignSystem sgn) (hins : IsNormalised sgn) (hF : F.ExtendsLocally)
    (hangle : ∀ j, j ≠ i → F.angle y j = F.angle x j)
    (hindex : ∑ k, ⌊F.angle y k / π⌋ - ∑ k, ⌊F.angle x k / π⌋ = 1) {ε : ℤ}
    (hO : (orientationOfSigns hsys hins hF fun _ h => h).HasDiskSign
      (complexPath d (SymmetricProductSpace S d)) φ O ε) (hOC : ∀ u ∈ O, ∀ z, u z ∈ boxSet C) :
    ∃ (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) (w : ℝ × ℝ → Fin d → ℂ)
      (t : ℝ), IsPotential (F.angle x) (shiftEnd 0 (F.angle y)) P ∧ IsDiagonal P ∧
        IsModelFraming f P ∧ f.m = 0 ∧ f.n = 1 ∧ w ∈ stripSections d ∧ modelOperator P w = 0 ∧
          (∀ j, 0 < f.Q w j) ∧ 0 < (w (0, t) i).re ∧
            sgn (F.angle x) (shiftEnd 0 (F.angle y)) P f = ε := by
  obtain ⟨hbox, rfl, rfl, ha, hb, hbs, hx, hy, ⟨μ, hα⟩, ⟨ν, hν, hβ⟩, hl, hr, harc, hshort⟩ := h
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) := IsManifold.real_of_complex _
  obtain ⟨hI, hOm, u, hu, r, f, hrφ, hmap, hlin, hm, hn, hf, ⟨v, hv, hvel, hpos⟩, rfl⟩ := hO
  have hol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d (SymmetricProductSpace S d)) u := by
    obtain ⟨w₀, hw₀, rfl⟩ := hOm
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hu
    exact (translate_mem_moduliSpace hw₀ τ).2.2.2
  have hext : ∀ z, diskExtension u z ∈ boxSet C := fun z => by
    rw [diskExtension]
    split_ifs
    exacts [hOC u hu _, hOC u hu _]
  obtain ⟨G, w, hG, hGd, hw, hwv, hw0, hsp, hbot, htop, hin⟩ := hbox.exists_gauge_velocity ha hb hbs
    hI hF hα hβ hangle hindex hrφ.1 hol hmap hlin (fun p hp => hmap p hp ▸ hext _) hx hy hm hn hf hv
    hvel
  obtain ⟨t, ht⟩ := exists_speed_of_arc hsp
    (fun he => (hν _ (hin 0)).ne' (by rw [he, sub_self, zero_mul])) hshort (hl ▸ hbot) (hr ▸ htop)
    fun t => harc _ (hin t)
  have hlev := changeBorder_level G (fun p => Ring.inverse (G p)) f
  refine ⟨gaugePotential r G, changeBorder G (fun p => Ring.inverse (G p)) f, w, t,
    hG.isPotential hrφ.1, hGd, hG.isModelFraming hI hF hrφ.1 hf, hlev.1.trans hm, hlev.2.trans hn,
    hw, hw0, pos_changeBorder hwv hpos, ?_, ?_⟩
  · rw [← mul_assoc] at ht
    exact (pos_iff_pos_of_mul_pos ht).1 (hν _ (hin t))
  · exact (orientationSign_complexPath hI hF hrφ.1 hsys.isModelSign hG hf).symm

/-- **Discs in lenses along whose edges the frames point have the same sign** when the frames of the
tori have the same angles at their ends. -/
theorem IsFramedLens.eq_sign (h : IsFramedLens F a b i C x y θ θ')
    (h' : IsFramedLens F a' b' i C' x' y' η η') (hx : F.angle x' = F.angle x)
    (hy : F.angle y' = F.angle y) (hangle : ∀ j, j ≠ i → F.angle y j = F.angle x j)
    (hindex : ∑ k, ⌊F.angle y k / π⌋ - ∑ k, ⌊F.angle x k / π⌋ = 1) (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (hF : F.ExtendsLocally) {ε ε' : ℤ}
    (hO : (orientationOfSigns hsys hins hF fun _ h => h).HasDiskSign
      (complexPath d (SymmetricProductSpace S d)) φ O ε)
    (hO' : (orientationOfSigns hsys hins hF fun _ h => h).HasDiskSign
      (complexPath d (SymmetricProductSpace S d)) φ' O' ε')
    (hOC : ∀ u ∈ O, ∀ z, u z ∈ boxSet C) (hOC' : ∀ u ∈ O', ∀ z, u z ∈ boxSet C') : ε' = ε := by
  obtain ⟨P, f, w, t, hP, hPd, hf, hm, hn, hw, hw0, hq, ht, rfl⟩ :=
    h.exists_solution hsys hins hF hangle hindex hO hOC
  obtain ⟨P', f', w', t', hP', hPd', hf', hm', hn', hw', hw0', hq', ht', rfl⟩ :=
    h'.exists_solution hsys hins hF (by rwa [hx, hy]) (by rwa [hx, hy]) hO' hOC'
  have hgx := F.isGeneric x x.2
  have hgy := isGeneric_shiftEnd 0 (F.isGeneric y y.2)
  rw [hx, hy] at hP' ⊢
  simpa [sign_pos ht, sign_pos ht'] using sign_mul_eq_of_isDiagonal (hsys.isModelSign _ _ hgx hgy)
    hgx hgy hP hP' hPd hPd' hf hf' hm hn hm' hn' hw hw' hw0 hw0' hq hq' ht.ne' ht'.ne'

end RefinedNotions.SignedNaturality

end
