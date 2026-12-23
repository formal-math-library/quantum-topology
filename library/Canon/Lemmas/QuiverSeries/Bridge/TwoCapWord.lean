/-
A link with few maxima of the height has a diagram with equally few caps.
-/
import Canon.Knot.RationalLink
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedSlabs
import Canon.Lemmas.QuiverSeries.Bridge.MaximaBound
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.MorseFamily

/-!
# Diagrams of links with few maxima

A link in Morse position is moved into general position with respect to the plane and the height
by an isotopy that is arbitrarily short, so the caps of the word of the diagram are no more than
the maxima of the link. In particular a rational link has a diagram whose word has at most two
caps.

* `QuiverSeries.numCaps_le_encard_maxParams`: the caps of a word are maxima.
* `QuiverSeries.exists_isMorseWord_numCaps_le`: the diagram of a link in Morse position.
* `QuiverSeries.exists_isMorseWord_of_isRationalLink`: the diagram of a rational link.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open scoped ContDiff Manifold

namespace QuiverSeries

variable {k : ℕ}

/-- The parameters of the maxima of the height of a closed tangle. -/
abbrev tangleMaxima (T : TangleB 0 k) : Set (Fin k × ℝ) :=
  maxParams fun j t => (T.circle j t).2.2

/-- The height of a curve differentiates to the height of the velocity. -/
theorem deriv_height {γ : ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => (γ s).2.2) t = (deriv γ t).2.2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    |>.comp_hasDerivAt t ((h.differentiable (by simp)) t).hasDerivAt |>.deriv

/-- **The caps of the word of a closed diagram are maxima of the height.** -/
theorem numCaps_le_encard_maxParams {T : TangleB 0 k} {w : List (Slab RibbonCat.sig)}
    (hw : T.IsMorseWord w) : (Kontsevich.Plat.numCaps w : ℕ∞) ≤ (tangleMaxima T).encard := by
  classical
  obtain ⟨zs, ws, hzs, -, hitem, rfl, -⟩ := hw
  have hcount : ∀ {zs : List ℝ} {ws : List (List (Slab RibbonCat.sig))},
      zs.Pairwise (· < ·) → List.Forall₂ (T.IsItemAt 0 T.width []) zs ws →
      ∃ S : Finset ℝ, (∀ z ∈ S, z ∈ zs) ∧ S.card = Kontsevich.Plat.numCaps ws.flatten ∧
        ∀ z ∈ S, ∃ x s, T.IsTurn (x, z) true s := by
    intro zs ws hp h
    induction h with
    | nil => exact ⟨∅, by simp, rfl, by simp⟩
    | @cons z ws₀ zs' ws' hz _ ih =>
      rw [List.pairwise_cons] at hp
      obtain ⟨S, hS, hcard, hturn⟩ := ih hp.2
      rcases hz with ⟨-, ⟨L, g, R⟩, hlay, rfl⟩ | ⟨m, hm, -⟩
      · obtain ⟨-, x, -, -, hnode, -, -⟩ := hlay
        cases g with
        | box g => exact ⟨S, fun y hy => List.mem_cons_of_mem _ (hS y hy), hcard, hturn⟩
        | cup s => exact ⟨S, fun y hy => List.mem_cons_of_mem _ (hS y hy), hcard, hturn⟩
        | cap s =>
          refine ⟨insert z S, fun y hy => ?_, ?_, fun y hy => ?_⟩
          · rcases Finset.mem_insert.1 hy with rfl | hy
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hS y hy)
          · rw [Finset.card_insert_of_notMem fun hz' => lt_irrefl z (hp.1 z (hS z hz')), hcard]
            rfl
          · rcases Finset.mem_insert.1 hy with rfl | hy
            · exact ⟨x, s, hnode⟩
            · exact hturn y hy
      · exact absurd hm (List.not_mem_nil)
  obtain ⟨S, -, hcard, hturn⟩ := hcount hzs hitem
  have hex : ∀ z ∈ S, ∃ p ∈ tangleMaxima T, (T.circle p.1 p.2).2.2 = z := by
    intro z hz
    obtain ⟨x, s, κ, t, -, hq, h1, h2, -⟩ := hturn z hz
    rcases κ with i | j
    · exact i.elim0
    simp only [if_true] at h2
    have hcd : ContDiff ℝ ∞ (T.circle j) := T.circle_contDiff j
    have e : Int.fract t = t - (⌊t⌋ : ℤ) * 1 := by rw [mul_one, Int.fract]
    have hper : Function.Periodic (fun t => (T.circle j t).2.2) 1 := fun t => by
      simp only [T.circle_periodic j t]
    refine ⟨(j, Int.fract t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩, ?_⟩
    · show deriv (fun t => (T.circle j t).2.2) (Int.fract t) = 0
      rw [e]
      exact ((periodic_deriv hper).sub_int_mul_eq _).trans ((deriv_height hcd t).trans h1)
    · show deriv (deriv fun t => (T.circle j t).2.2) (Int.fract t) < 0
      rw [e]
      refine ((periodic_deriv (periodic_deriv hper)).sub_int_mul_eq _).trans_lt ?_
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    · show (T.circle j (Int.fract t)).2.2 = z
      rw [e]
      exact (hper.sub_int_mul_eq _).trans (congrArg Prod.snd hq)
  choose p hp hpz using hex
  rw [← hcard, ← Finset.card_attach, ← Finset.card_image_of_injective S.attach
    (f := fun z => p z.1 z.2) (fun y y' h => Subtype.ext (by
      rw [← hpz y.1 y.2, ← hpz y'.1 y'.2]
      exact congrArg (fun q => (T.circle q.1 q.2).2.2) h)),
    ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun q hq => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hq
    exact hp z.1 z.2

/-- **A link in Morse position has a diagram with no more caps than maxima.** -/
theorem exists_isMorseWord_numCaps_le {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsMorse) :
    ∃ (T : TangleB 0 k) (w : List (Slab RibbonCat.sig)), T.IsMorseWord w ∧
      L.IsotopicB (Kontsevich.circleLink3 T) ∧
      (Kontsevich.Plat.numCaps w : ℕ∞) ≤
        {p | ∃ i t, L i t = p ∧ IsLocalMax (L.height i) t}.encard := by
  obtain ⟨T₀, A, B, C, -, hT₀, hiso⟩ := Kontsevich.exists_boxTangle L
  have hv : T₀.HasVerticalEnds := fun i => i.elim0
  obtain ⟨F, hF, hE, hF0, hF1, η, ζ, hcol⟩ :=
    exists_isCollared_family (isSmoothFamily_const T₀) (hasFixedEnds_const T₀) hv hv
  obtain ⟨G, hG, -, hG0, -, -, hgen⟩ := exists_generic_heights_family hF hE hcol
    (fun u hu => (hF0 u hu).trans (hF0 0 le_rfl).symm)
    (fun u hu => (hF1 u hu).trans (hF1 1 le_rfl).symm)
  have hG0' : G 0 = T₀ := hG0.trans (hF0 0 le_rfl)
  -- the height along the circles at the time zero
  have hz : ∀ j, (fun t => ((G 0).circle j t).2.2) =
      fun t => L.height j (2 * Real.pi * t) + B := fun j => funext fun t => by
    rw [hG0', hT₀]; rfl
  have hh : ∀ j, ContDiff ℝ ∞ (L.height j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.contDiff j)
  have hd1 : ∀ j, deriv (fun t => L.height j (2 * Real.pi * t) + B) =
      fun t => 2 * Real.pi * deriv (L.height j) (2 * Real.pi * t) := fun j => funext fun t => by
    rw [deriv_add_const, deriv_comp_mul_left, smul_eq_mul]
  have hd2 : ∀ j t, deriv (deriv fun t => L.height j (2 * Real.pi * t) + B) t =
      (2 * Real.pi) * ((2 * Real.pi) * deriv (deriv (L.height j)) (2 * Real.pi * t)) := fun j t => by
    rw [hd1, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hsmall := eventually_encard_maxParams_le
    (f := fun j q => ((G q.1).circle j q.2).2.2)
    (fun j => (contDiff_snd.comp contDiff_snd).comp (hG.2.2.2 j))
    (fun j u t => by simp only [(G u).circle_periodic j t])
    (fun j t h => by
      dsimp only at h ⊢
      rw [hz, hd1] at h
      rw [hz, hd2]
      exact mul_ne_zero hpi.ne' (mul_ne_zero hpi.ne'
        (hL j _ ((mul_eq_zero.1 h).resolve_left hpi.ne'))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  have hε : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨u, hu, hM⟩ := exists_isMorseAt_mem_Ioo hG hε
    fun v hv => hgen v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
  obtain ⟨w, hw⟩ := IsMorseAt.exists_isMorseWord (G := G) hM fun i => i.elim0
  refine ⟨G u, w, hw, ?_, (numCaps_le_encard_maxParams hw).trans ?_⟩
  · have e : T₀.circleLink.IsotopicB (G u).circleLink := by
      have h := IsSmoothFamily.isotopic_circleLink
        (hG.comp (contDiff_id.mul (contDiff_const (c := u))))
      simpa [hG0'] using h
    exact hiso.symm.trans (e.map Kontsevich.ofBoxSpace Kontsevich.ofBoxSpace.contDiff.contMDiff
      Kontsevich.ofBoxSpace_injective fun x => by
        rw [mfderiv_eq_fderiv, Kontsevich.ofBoxSpace.fderiv]
        exact Kontsevich.ofBoxSpace_injective)
  refine (hball (y := u) ?_).trans ?_
  · rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans_le (min_le_left _ _)
  refine Set.encard_le_encard_of_injOn (f := fun q => L q.1 (2 * Real.pi * q.2))
    (fun q hq => ⟨q.1, 2 * Real.pi * q.2, rfl, ?_⟩) fun q hq q' hq' h => ?_
  · obtain ⟨-, h1, h2⟩ := hq
    dsimp only at h1 h2
    rw [hz, hd1] at h1
    rw [hz, hd2] at h2
    refine isLocalMax_of_deriv_deriv_neg ?_ ((mul_eq_zero.1 h1).resolve_left hpi.ne')
      (hh q.1).continuous.continuousAt
    nlinarith [mul_pos hpi hpi]
  · obtain ⟨hj, n, hn⟩ := L.injective h
    have e : q.2 - q'.2 = n := by
      have : 2 * Real.pi * (q.2 - q'.2) = 2 * Real.pi * n := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have : Int.fract q.2 = Int.fract q'.2 := by
      rw [show q.2 = q'.2 + n by linarith, Int.fract_add_intCast]
    rw [Int.fract_eq_self.2 hq.1, Int.fract_eq_self.2 hq'.1] at this
    exact Prod.ext hj this

/-- **A rational link has a diagram with at most two caps.** -/
theorem exists_isMorseWord_of_isRationalLink {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Knot.IsRationalLink L) :
    ∃ (T : TangleB 0 k) (w : List (Slab RibbonCat.sig)), T.IsMorseWord w ∧
      L.IsotopicB (Kontsevich.circleLink3 T) ∧ Kontsevich.Plat.numCaps w ≤ 2 := by
  obtain ⟨-, L', hiso, hM, hmax⟩ := hL
  obtain ⟨T, w, hw, hT, hcaps⟩ := exists_isMorseWord_numCaps_le hM
  exact ⟨T, w, hw, hiso.trans hT, by exact_mod_cast hcaps.trans hmax⟩

end QuiverSeries
