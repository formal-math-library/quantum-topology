/-
The natural coordinates of two transverse measured foliations.
-/
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Surface.MeasuredFoliation.OfPair
import Canon.Lemmas.Surface.MeasuredFoliation.Prongs
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Pairs of measured foliations and their natural coordinates

Two transverse measured foliations of an oriented surface with marked points form a pair given by
natural coordinates. So pseudo-Anosov homeomorphisms, defined by natural coordinates, are those that
carry two transverse measured foliations to themselves with their measures multiplied by a number
and by its inverse.

## Main definitions and results

* `Surface.TransverseMeasuredFoliations.ofMeasured`: the pair of two measured foliations.
* `Surface.isPseudoAnosovMap_iff_exists_measuredFoliation`: pseudo-Anosov homeomorphisms.
-/

open Filter Manifold Set Topology

noncomputable section

namespace Surface

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar}

section Oriented

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) 1 Sbar]
  {o : Manifold.Orientation (𝓡 2) Sbar} {F G : MeasuredFoliation P}

/-- At a regular point a natural chart is a coordinate with two prongs. -/
theorem IsNaturalChart.exists_coordinate {N₀ : OpenPartialHomeomorph Sbar ℂ}
    (h₀ : IsNaturalChart o F G N₀) {q : Sbar} (hq : q ∈ N₀.source) :
    ∃ h : OpenPartialHomeomorph Sbar ℂ, q ∈ h.source ∧ h q = 0 ∧
      ∀ N, IsNaturalChart o F G N → ∀ x ∈ N.source, x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (N w - a) ^ 2 = h w ^ 2 := by
  refine ⟨N₀.transHomeomorph (Homeomorph.addRight (-N₀ q)), hq, add_neg_cancel _,
    fun N hN x hx hx' => ?_⟩
  obtain ⟨ε, d, h⟩ := h₀.exists_eq hN hx' hx
  refine ⟨((ε : ℤ) : ℂ) * N₀ q + d, h.mono fun w hw => ?_⟩
  show _ = (N₀ w + -N₀ q) ^ 2
  rw [hw]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> ring

variable {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {F G : MeasuredFoliation (range ι)ᶜ}

/-- The pair of two transverse measured foliations. -/
def TransverseMeasuredFoliations.ofMeasured [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
    (hι : IsOpenEmbedding ι) (hP : (range ι)ᶜ.Finite) (h : F.IsTransverseTo G.toSingularFoliation) :
    TransverseMeasuredFoliations ι where
  t2Space := inferInstance
  isOpenEmbedding := hι
  finite_punctures := hP
  singular := ι ⁻¹' F.singular
  charts := {e | ∃ N, IsNaturalChart o F G N ∧ e.source ⊆ ι ⁻¹' N.source ∧ ∀ w, e w = N (ι w)}
  finite_singular := F.finite_singular.preimage hι.injective.injOn
  disjoint_singular := by
    rintro e ⟨N, hN, he, -⟩
    exact disjoint_left.2 fun x hx => (hN.isHeight_im _ (he hx)).hasLevels.1
  exists_chart x hx := by
    obtain ⟨N, hN, hxN⟩ := exists_isNaturalChart o h hx
    have : Nonempty S := ⟨x⟩
    exact ⟨(hι.toOpenPartialHomeomorph ι).trans N, ⟨N, hN, fun w hw => hw.2, fun _ => rfl⟩,
      trivial, hxN⟩
  compatible := by
    rintro e ⟨N, hN, he, heN⟩ e' ⟨N', hN', he', heN'⟩ x hx
    obtain ⟨ε, d, h⟩ := hN.exists_eq hN' (he hx.1) (he' hx.2)
    refine ⟨ε, d, (hι.continuous.continuousAt.eventually h).mono fun w hw => ?_⟩
    rw [heN, heN', hw]
  prongs q hq := by
    by_cases hqs : q ∈ F.singular
    · obtain ⟨p, k, hp, hp', hqk, hk0, hk⟩ := exists_prong_coordinate o h hqs
      refine ⟨p, k, hp, ?_, hqk, hk0, ?_⟩
      · rintro ⟨y, -, rfl⟩
        exact hp' fun hy => hy (mem_range_self y)
      · rintro e ⟨N, hN, he, heN⟩ x hx hxk
        obtain ⟨a, ha⟩ := hk N hN _ (he hx) hxk
        refine ⟨a, (hι.continuous.continuousAt.eventually ha).mono fun w hw => ?_⟩
        rw [heN, hw]
    · obtain ⟨N₀, hN₀, hq₀⟩ := exists_isNaturalChart o h hqs
      obtain ⟨k, hqk, hk0, hk⟩ := hN₀.exists_coordinate hq₀
      refine ⟨2, k, one_le_two, ?_, hqk, hk0, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hqs hy).elim
      · rintro e ⟨N, hN, he, heN⟩ x hx hxk
        obtain ⟨a, ha⟩ := hk N hN _ (he hx) hxk
        refine ⟨a, (hι.continuous.continuousAt.eventually ha).mono fun w hw => ?_⟩
        rw [heN, hw]

/-- A homeomorphism that carries two transverse measured foliations to themselves, with measures
multiplied by `c` and `c⁻¹`, stretches the pair. -/
theorem TransverseMeasuredFoliations.isStretchedBy_ofMeasured [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (hι : IsOpenEmbedding ι) (hP : (range ι)ᶜ.Finite)
    (h : F.IsTransverseTo G.toSingularFoliation) {φ : S ≃ₜ S} {ψ : Sbar ≃ₜ Sbar}
    (hψ : ∀ x, ψ (ι x) = ι (φ x)) {c : ℝ} (hc : 0 < c) (hF : F.IsCarriedTo F ψ c)
    (hG : G.IsCarriedTo G ψ c⁻¹) : (ofMeasured o hι hP h).IsStretchedBy φ c := by
  constructor
  · ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image]
    show ι x ∈ F.singular ↔ ι (φ x) ∈ F.singular
    rw [← hψ, ← hF.image_singular, ψ.injective.mem_set_image, hF.image_singular]
  · rintro e ⟨N, hN, he, heN⟩ e' ⟨N', hN', he', heN'⟩ x hx hx'
    have hx'' : ψ (ι x) ∈ N'.source := hψ x ▸ he' hx'
    obtain ⟨τ, b, hb⟩ := (hN.isHeight_im _ (he hx)).exists_eq
      (hF.isHeight hc (hN'.isHeight_im _ hx''))
    obtain ⟨σ, a, ha⟩ := (hN.isHeight_re _ (he hx)).exists_eq
      (hG.isHeight (inv_pos.2 hc) (hN'.isHeight_re _ hx''))
    refine ⟨σ, τ, c * a, c⁻¹ * b, ?_⟩
    filter_upwards [hι.continuous.continuousAt.eventually ha,
      hι.continuous.continuousAt.eventually hb] with w h1 h2
    rw [heN, heN', ← hψ]
    constructor
    · rw [← mul_inv_cancel_left₀ hc.ne' (N' (ψ (ι w))).re, h1]
      ring
    · rw [← inv_mul_cancel_left₀ hc.ne' (N' (ψ (ι w))).im, h2]
      ring

end Oriented

variable {S : Type*} [TopologicalSpace S] {ι : S → Sbar}

/-- **Pseudo-Anosov homeomorphisms in terms of measured foliations.** A homeomorphism of a closed
surface with marked points is pseudo-Anosov exactly when there are two transverse measured
foliations, given by Borel measures on the transverse arcs, and a number `c > 1` such that the
homeomorphism carries the one to itself with its measure multiplied by `c`, the other with its
measure multiplied by `c⁻¹`. -/
theorem isPseudoAnosovMap_iff_exists_measuredFoliation {g n : ℕ} (hι : IsPuncturedSurface ι g n)
    {φ : S ≃ₜ S} {ψ : Sbar ≃ₜ Sbar} (hψ : ∀ x, ψ (ι x) = ι (φ x)) :
    IsPseudoAnosovMap ι φ ↔ ∃ (F G : MeasuredFoliation (range ι)ᶜ) (c : ℝ), 1 < c ∧
      F.IsTransverseTo G.toSingularFoliation ∧ F.IsCarriedTo F ψ c ∧ G.IsCarriedTo G ψ c⁻¹ := by
  constructor
  · rintro ⟨-, c, T, hc, hT⟩
    obtain ⟨F, G, h⟩ := hT.exists_isCarriedTo (zero_lt_one.trans hc) hψ
    exact ⟨F, G, c, hc, h⟩
  · rintro ⟨F, G, c, hc, hFG, hF, hG⟩
    obtain ⟨e⟩ := FurtherTheory.nonempty_homeomorph_standard hι.1
    have := e.symm.t2Space
    obtain ⟨_, _, o, -⟩ := e.exists_orientation_pullback (standardOrientation g)
    exact ⟨⟨g, n, hι⟩, c, .ofMeasured o hι.2.1 hι.2.2.1 hFG, hc,
      TransverseMeasuredFoliations.isStretchedBy_ofMeasured o hι.2.1 hι.2.2.1 hFG hψ
        (zero_lt_one.trans hc) hF hG⟩

end Surface
