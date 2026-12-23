/-
The image of a Lagrangian under rescaled transport for a potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Continuation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Links
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.TransportPath
import Canon.Lemmas.SymplecticKhovanov.Potential.FloerDataExists
import Canon.Lemmas.SymplecticKhovanov.Potential.Nested
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Data

/-!
# Images under rescaled transport for the potentials of the slices

Along a loop of centred configurations two rescaled transports of one compact exact Lagrangian have
isotopic images, and the graded image in data for a braid is linked to the graded Lagrangian.

## Main results

* `KahlerPotential.IsRescaledTransport.areExactIsotopic_flat`: comparison with flat transport.
* `KahlerPotential.areHamiltonianIsotopic_of_isRescaledTransport`
* `KahlerPotential.InvariantData.linkedAlong_image`
-/

open Braid Function Set SymplecticKhovanov SeidelSmith SeidelSmith.Transport
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace KahlerPotential

/-- **Rescaled transport for a potential is isotopic to flat transport**, after the maps of a Moser
family. -/
theorem IsRescaledTransport.areExactIsotopic_flat {B E W : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {G : B × E → W} {O : Set B} (hG : IsTameFamily G O) {b : ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ O) {Φ : E → ℝ} (hΦ : ∀ a, IsCompact {y | Φ y ≤ a})
    {g g' : ℝ → E → E} (hg : IsMoserFamily G b (Icc 0 1) 1 (fun _ => Φ) g g') {c σ : ℝ}
    {U : E → ℝ → E} (hU : IsRescaledTransport Φ (fun s => level G (b s)) c σ U) {d : ℕ}
    {L : Set E} (hL : IsPotentialPath d (fun _ => level G (b 0)) (fun _ => Φ) L fun _ => id)
    (hc : ∀ y ∈ L, Φ y ≤ c) {c' σ' : ℝ} {V : E → ℝ → E}
    (hV : EmbeddedKahler.IsRescaledTransport (fun s => level G (b s)) c' σ' V)
    (hc' : ∀ y ∈ g' 0 '' L, ‖y‖ ^ 2 / 4 ≤ c') :
    AreExactIsotopic d (level G (b 1)) ((fun y => V y (1 + σ')) '' (g' 0 '' L))
      (g' 1 '' ((fun y => U y (1 + σ)) '' L)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨f, f', hf, hf', hU'⟩ := hU.exists_isPotentialPath hG hb hbO hΦ hL hc
  have k1 := (hg.isExactPath hG hbO one_ne_zero hf).areExactIsotopic_transport hG hb hbO hV hc'
  have k2 := (hg.comp (ι := fun _ : ℝ => (1 : ℝ)) (S' := Icc 0 1) contDiff_const
    fun _ _ => h1).isExactPath hG (fun _ _ => hbO 1 h1) one_ne_zero hf'
  simp only [comp_apply, image_image, hg.right_inverse] at k1 k2 ⊢
  refine k1.trans (hG.isRegularFibre (hbO 1 h1)) ⟨_, k2, ?_⟩
  rw [image_image]
  exact image_congr fun y hy => by rw [hg.right_inverse, (hU' y hy 1 h1).2, mul_one]

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ} {γ : ℝ → Fin (2 * n) → ℂ}
  {L : Set (Slice n)} {c σ c' σ' : ℝ} {U U' : Slice n → ℝ → Slice n} {β : BraidGroup n}

/-- A compact exact Lagrangian, as a constant path. -/
theorem IsCompactExactLagrangian.isPotentialPath (hn : 1 ≤ n) (hμ : Injective μ) {Φ : Slice n → ℝ}
    (hL : IsCompactExactLagrangian Φ (fibre n μ) L) :
    IsPotentialPath (2 * n) (fun _ => fibre n μ) (fun _ => Φ) L fun _ => id := by
  obtain ⟨k, hk, hkL⟩ := hL.isExactFor
  exact ⟨hL.isCompact, hL.isSubmanifold fun _ => finrank_tangent_fibre hn hμ, contDiff_snd,
    fun _ _ => rfl, fun _ _ => hL.subset, fun _ _ => injOn_id _,
    fun _ _ y _ v _ hv => by simpa using hv, fun _ => k, hk.comp contDiff_snd,
    fun _ _ y hy v hv => by
      rw [fderiv_id]
      exact hkL y hy v hv⟩

/-- **Two rescaled transports have isotopic images.** -/
theorem areHamiltonianIsotopic_of_isRescaledTransport (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hγ : IsCentredLoop μ γ)
    (hL : IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L)
    (hU : IsRescaledTransport (slicePotential n φ) (fun s => fibre n (γ s)) c σ U)
    (hc : ∀ y ∈ L, slicePotential n φ y ≤ c)
    (hU' : IsRescaledTransport (slicePotential n φ) (fun s => fibre n (γ s)) c' σ' U')
    (hc' : ∀ y ∈ L, slicePotential n φ y ≤ c') :
    AreHamiltonianIsotopic (slicePotential n φ) (fibre n μ) ((fun y => U y (1 + σ)) '' L)
      ((fun y => U' y (1 + σ')) '' L) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := isTameFamily_fibreEquation hn
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ {μ | Injective μ} := fun s hs => (hγ.2.2.2 s hs).1
  obtain ⟨hγs, rfl, hγ1, -⟩ := hγ
  have h0 := hi 0 (by simp)
  have hF : fibre n (γ 0) = fibre n (γ 1) := fibre_eq_of_range_eq (hi 1 h1) h0 hγ1.symm
  have hL' := hL.isPotentialPath hn h0
  obtain ⟨g, g', hg, -⟩ := hφ.exists_isMoserFamily hn hG hγs isClosed_Icc hi
  have hm := hg.isFlatModel hG (p := (1, 1)) ⟨trivial, h1⟩ (hi 1 h1)
  have hg1 := hg.comp (contDiff_prodMk_right (1 : ℝ)) (S' := Icc 0 1) fun s hs => ⟨trivial, hs⟩
  simp only [comp_def, slicePotential_summandPath_one] at hg1 hm
  simp only [← level_fibreEquation hn] at hU hU' hL' hF hL ⊢
  obtain ⟨c₀, σ₀, V, -, hV, hc₀, -⟩ := hG.exists_transport hγs hi
    (hL.isCompact.image (f := g' (1, 0))
      (hg.contDiff_inverse.comp (contDiff_prodMk_right (1, 0))).continuous)
    ((image_mono hL.subset).trans
      (hg.mapsTo_inverse (1, 0) ⟨trivial, left_mem_Icc.2 zero_le_one⟩).image_subset)
  have k := hU.areExactIsotopic_flat hG hγs hi hφ.isCompact_sublevel hg1 hL' hc hV hc₀
  have k' := hU'.areExactIsotopic_flat hG hγs hi hφ.isCompact_sublevel hg1 hL' hc' hV hc₀
  have hY := hG.isRegularFibre (hi 1 h1)
  rw [hF]
  exact (hm.areHamiltonianIsotopic_iff hφ.contDiff_slicePotential).2
    (((k.symm hY).trans hY k').areHamiltonianIsotopic hY)

namespace InvariantData

variable (D : KahlerPotential.InvariantData φ n β)
  {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p : Path x x}

/-- **The graded image of the Lagrangian is linked to it** along the loop of the data. -/
theorem linkedAlong_image (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ) (hp : HasTrace D.loop p) :
    LinkedAlong p D.lagrangian D.grading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := isTameFamily_fibreEquation hn
  have hγ := D.isBraidLoop.1
  have hU := D.isRescaledTransport
  have hσ := hU.rescaling_pos
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, D.loop s ∈ {μ | Injective μ} := fun s hs => (hγ.2.2.2 s hs).1
  have hL := (isCompactExactLagrangian_of_isNested hn hφ D.isNestedMatchingLagrangian)
    |>.isPotentialPath hn (hγ.2.1 ▸ hi 0 (by simp))
  rw [← hγ.2.1] at hL
  simp only [← level_fibreEquation hn] at hU hL
  obtain ⟨f, f', hf, hf', hv⟩ := hU.exists_isPotentialPath hG hγ.1 hi hφ.isCompact_sublevel hL
    D.le_level
  have hfU := fun y hy r hr => (hv y hy r hr).1
  have hfU' := fun y hy r hr => (hv y hy r hr).2
  obtain ⟨r, hr, hrf⟩ := hf.exists_reverse
  simp only [level_fibreEquation hn] at hf hf'
  have hr1 : ∀ y ∈ D.lagrangian, r 1 (f 1 y) = y := fun y hy => by
    rw [hrf 1 y hy, sub_self, hf.zero y hy]
  have hΦ : ContDiff ℝ ∞ (uncurry fun _ : ℝ => slicePotential n φ) :=
    hφ.contDiff_slicePotential.comp contDiff_snd
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z v, v ≠ 0 → 0 < levi (slicePotential n φ) z v :=
    fun _ _ z _ hv => hφ.levi_pos z hv
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 1 + D.rescaling * s ∈ Icc 0 (1 + D.rescaling) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  -- over the loop
  have g₁ : IsGradedPotentialPath (fibreVolume n) (fun r => fibre n (D.loop r))
      (fun _ => slicePotential n φ) D.lagrangian f D.transportedGrading :=
    { hf with
      continuousOn := D.continuousOn_transportedGrading.mono
        (prod_mono Subset.rfl (Icc_subset_Icc_right (by linarith)))
      hasSquaredPhase := fun y hy s hs => by
        have h2 := D.hasSquaredPhase y hy s ⟨hs.1, by linarith [hs.2]⟩
        rwa [← image_congr fun z hz => hfU z hz s hs, ← hfU y hy s hs] at h2 }
  have l₁ := g₁.linkedAlong hγ.1 hΦ hpos hp (.refl p) D.transportedGrading_zero
    (a' := fun z => D.transportedGrading (r 1 z) 1) fun z hz => by rw [hr1 z hz]
  -- in the last fibre
  have g₂ : IsGradedPotentialPath (fibreVolume n) (fun _ => fibre n (D.loop 1))
      (fun _ => slicePotential n φ) (f 1 '' D.lagrangian) f'
      fun z s => D.transportedGrading (r 1 z) (1 + D.rescaling * s) :=
    { hf' with
      continuousOn := D.continuousOn_transportedGrading.comp
        (f := fun q : Slice n × ℝ => (r 1 q.1, 1 + D.rescaling * q.2))
        (((hr.contDiff.comp (contDiff_prodMk_right 1)).continuous.comp continuous_fst).prodMk
          (by fun_prop)).continuousOn (by
            rintro ⟨_, s⟩ ⟨⟨y, hy, rfl⟩, hs⟩
            exact ⟨mem_of_eq_of_mem (hr1 y hy) hy, hm s hs⟩)
      hasSquaredPhase := by
        rintro _ ⟨y, hy, rfl⟩ s hs
        have h2 := D.hasSquaredPhase y hy _ (hm s hs)
        rw [← image_congr fun z hz => hfU' z hz s hs, ← hfU' y hy s hs] at h2
        rwa [hr1 y hy, image_image] }
  have l₂ := g₂.linkedAlong (c := fun _ => D.loop 1) contDiff_const hΦ hpos (q := .refl x)
    (fun _ => by simpa using hp 1) (.refl _) (a := fun z => D.transportedGrading (r 1 z) 1)
    (a' := D.imageGrading) (fun z _ => by rw [mul_zero, add_zero]) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [hfU' y hy 1 h1, hr1 y hy, mul_one, D.imageGrading_eq y hy])
  have h2 : f' 1 '' (f 1 '' D.lagrangian) =
      (fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian := by
    rw [image_image]
    exact image_congr fun y hy => by rw [hfU' y hy 1 h1, mul_one]
  exact h2 ▸ (l₁.trans l₂).of_homotopic ⟨.transRefl p⟩

end InvariantData

end KahlerPotential
