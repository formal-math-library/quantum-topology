/-
Monodromies for a Kähler potential are flat monodromies between Moser's maps.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Alexander
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopic
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Monodromy
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FlatTransport
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatModel
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Data

/-!
# Monodromies for a Kähler potential

A path of potentials `Ψ` leads from the flat one to the Kähler potential `Ψ 1`, and `g` are Moser's
maps for the members of a family over a closed path `β`.  Moser's maps `k` for the first member
alone turn the monodromies for `Ψ 1` into flat monodromies, and there are monodromies for `Ψ 1` if
it has rescaled transports at arbitrarily high levels.

## Main results

* `KahlerPotential.IsMonodromy.flat`
* `KahlerPotential.exists_isMonodromy`
-/

open EmbeddedKahler Function Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  {β : ℝ → B} {Ψ : ℝ → E → ℝ} {g g' : ℝ × ℝ → E → E} {f : E → E}
  (h : IsTameFamily G O) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O)
  (hg : IsMoserFamily G (fun q : ℝ × ℝ => β q.2) (univ ×ˢ Icc 0 1) 1 (fun q => Ψ q.1) g g')
include h hβO hg

/-- At a time when the path meets the first member again, the maps are Moser's for that member. -/
theorem isMoserFamily_first {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hl : level G (β s) = level G (β 0)) :
    IsMoserFamily G (fun _ => β 0) (Icc 0 1) 1 Ψ (fun r => g (r, s)) fun r => g' (r, s) := by
  have h1 := hg.comp (contDiff_prodMk_left s) (S' := Icc 0 1) fun r _ => ⟨trivial, hs⟩
  obtain ⟨κ, hκ, hθ⟩ := h1.exact
  refine ⟨h1.contDiff, h1.contDiff_inverse, h1.left_inverse, h1.right_inverse, fun r hr => ?_,
    fun r hr => ?_, κ, hκ, fun r hr y hy v hv => ?_⟩
  · rw [← hl]
    exact h1.mapsTo r hr
  · rw [← hl]
    exact h1.mapsTo_inverse r hr
  · have hy' := hl.symm ▸ hy
    rw [← h.mem_tangent_iff (hβO 0 (left_mem_Icc.2 zero_le_one)) hy, ← hl,
      h.mem_tangent_iff (hβO s hs) hy'] at hv
    exact hθ r hr y hy' v hv

variable (hg0 : ∀ s y, g (0, s) y = y)
include hg0

/-- A map that is exact for the potential is, up to isotopy, the same flat map between Moser's maps
for the first member alone and for the ends of the path. -/
theorem areHamiltonianIsotopicMaps_moser (hF : level G (β 1) = level G (β 0)) {k k' : ℝ → E → E}
    (hk : IsMoserFamily G (fun _ => β 0) (Icc 0 1) 1 Ψ k k') (hk0 : ∀ y, k 0 y = y)
    (hf : KahlerPotential.IsExactSymplectomorphism (Ψ 1) (level G (β 0)) f) :
    EmbeddedKahler.AreHamiltonianIsotopicMaps (level G (β 0)) (fun y => k' 1 (f (k 1 y)))
      fun y => g' (1, 1) (f (g (1, 0) y)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hY := h.isRegularFibre (hβO 0 h0)
  have e1 := (isMoserFamily_first h hβO hg h0 rfl).areHamiltonianIsotopicMaps hk h (hβO 0 h0)
    one_ne_zero fun y _ => by rw [hg0, hk0]
  have e2 := hk.areHamiltonianIsotopicMaps (isMoserFamily_first h hβO hg h1 hF) h (hβO 0 h0)
    one_ne_zero fun y _ => by rw [hg0, hk0]
  have e3 := ((hk.isFlatModel h h1 (hβO 0 h0)).isExactSymplectomorphism_iff
    hf.isSymplecticSubmanifold.contDiff).1 hf
  simpa only [comp_def, id, hk.right_inverse] using
    hY.areHamiltonianIsotopicMaps_comp (hY.areHamiltonianIsotopicMaps_comp e1 (.refl e3)) e2

variable [FiniteDimensional ℝ B] (hβ : ContDiff ℝ ∞ β) (hc : ∀ a, IsCompact {y | Ψ 1 y ≤ a}) {C : ℝ}
  (hC : ∀ y v, 0 ≤ Ψ 1 y + C ∧ fderiv ℝ (Ψ 1) y v ^ 2 ≤ (Ψ 1 y + C) * levi (Ψ 1) y v)
include hβ hc hC

/-- **Monodromies for a potential are flat monodromies** between Moser's maps for the first
member. -/
theorem IsMonodromy.flat {k k' : ℝ → E → E}
    (hk : IsMoserFamily G (fun _ => β 0) (Icc 0 1) 1 Ψ k k') (hk0 : ∀ y, k 0 y = y)
    (hf : KahlerPotential.IsMonodromy (Ψ 1) (fun s => level G (β s)) f) :
    SymplecticKhovanov.IsMonodromy (fun s => level G (β s)) fun y => k' 1 (f (k 1 y)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hF, hfe, hfR⟩ := hf
  have hF' : level G (β 1) = level G (β 0) := hF
  have e1 := areHamiltonianIsotopicMaps_moser h hβO hg hg0 hF' hk hk0 hfe
  obtain ⟨T, hT, hTu⟩ := h.exists_isMonodromy hβ hβO hF
  have hg1 : IsMoserFamily G β (Icc 0 1) 1 (fun _ => Ψ 1) (fun s => g (1, s)) fun s => g' (1, s) :=
    hg.comp (contDiff_prodMk_right (1 : ℝ)) fun s hs => ⟨trivial, hs⟩
  refine hT.of_isotopic (h.isRegularFibre (hβO 0 h0)).isClosed
    (.trans ⟨hT.2.1, e1.2.1, fun K hKY hK => ?_⟩ e1.symm)
  -- a level above the compact set
  obtain ⟨R, hR⟩ := (hK.image (f := fun y => Ψ 1 (g (1, 0) y))
    (hfe.isSymplecticSubmanifold.contDiff.continuous.comp
      (hg.contDiff.comp (contDiff_prodMk_right _)).continuous)).bddAbove
  obtain ⟨c, τ, U, H, Θ, hRc, hU, hΘ, hΘf⟩ := hfR R
  obtain ⟨H₁, Θ₁, hΘ₁, h2⟩ := exists_flow_of_isRescaledTransport h hβ hβO hc hC hg1 hTu hU
  obtain ⟨H₂, Θ₂, hΘ₂, h3⟩ := hΘ₁.exists_concat
    ((hg1.isFlatModel h h1 (hβO 1 h1)).isHamiltonianFlow_flat (by rw [hF']; exact hΘ))
  rw [hF'] at hΘ₂
  refine ⟨H₂, Θ₂, hΘ₂, fun y hy => ?_⟩
  have hyR := hR (mem_image_of_mem _ hy)
  rw [h3, h2 y (hKY hy) (hyR.trans hRc), hg1.right_inverse,
    hΘf _ ⟨hg1.mapsTo 0 h0 (hKY hy), hyR⟩]

/-- **Monodromies for a potential exist**, if it has rescaled transports at high levels. -/
theorem exists_isMonodromy (hF : level G (β 1) = level G (β 0))
    (hU : ∀ R, ∃ c τ U, R ≤ c ∧ IsRescaledTransport (Ψ 1) (fun s => level G (β s)) c τ U) :
    ∃ f, KahlerPotential.IsMonodromy (Ψ 1) (fun s => level G (β s)) f := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨T, hT, hTu⟩ := h.exists_isMonodromy hβ hβO hF
  have hg1 : IsMoserFamily G β (Icc 0 1) 1 (fun _ => Ψ 1) (fun s => g (1, s)) fun s => g' (1, s) :=
    hg.comp (contDiff_prodMk_right (1 : ℝ)) fun s hs => ⟨trivial, hs⟩
  refine ⟨fun y => g (1, 1) (T (g' (1, 0) y)), hF, ?_, fun R => ?_⟩
  · have e1 := (isMoserFamily_first h hβO hg h1 hF).areHamiltonianIsotopicMaps
      (isMoserFamily_first h hβO hg h0 rfl) h (hβO 0 h0) one_ne_zero fun y _ => by rw [hg0, hg0]
    obtain ⟨_, _, _, -, hU⟩ := hU 0
    refine ((hg1.isFlatModel h h0 (hβO 0 h0)).isExactSymplectomorphism_iff
      hU.isKahlerPotential.contDiff).2 ?_
    simp only [hg1.left_inverse]
    exact e1.2.1.comp hT.2.1
  · obtain ⟨c, τ, U, hRc, hU⟩ := hU R
    obtain ⟨H₁, Θ₁, hΘ₁, h2⟩ := exists_flow_of_isRescaledTransport h hβ hβO hc hC hg1 hTu hU
    obtain ⟨H₂, Θ₂, hΘ₂, h3⟩ := hΘ₁.exists_reverse
    refine ⟨c, τ, U, _, _, hRc, hU, hF ▸ (hg1.isFlatModel h h1 (hβO 1 h1)).isHamiltonianFlow
      hU.isKahlerPotential.contDiff hΘ₂, fun y ⟨hy, hyR⟩ => ?_⟩
    have hy' := hg1.mapsTo_inverse 0 h0 hy
    have h4 := h2 _ hy' (by rw [hg1.right_inverse]; exact hyR.trans hRc)
    rw [hg1.right_inverse] at h4
    simp only [← h4]
    rw [h3 _ (by rw [hF]; exact hT.2.1.bijOn.mapsTo hy')]

end KahlerPotential
