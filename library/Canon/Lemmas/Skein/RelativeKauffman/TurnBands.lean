/-
Links that respect the directions of the framed points: isotopies and skein relations.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.FurtherNotions.TransverseEnds.Directions
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.Relative.TransverseToBoundary
import Canon.Lemmas.Skein.RelativeKauffman.DirectedTransfer

/-!
# Isotopies and skein relations of links that respect the directions of the framed points

The bands of a relative framed link may run through the framed points in either direction.  If the
link respects the directions, then all its parametrisations respect them after some rectangles have
been turned over.  So an isotopy that starts at such a link is an isotopy of links which respect the
directions, and the strips of a skein relation between such links are pieces of bands which respect
the directions.  This is one half of `Skein.IsMadeTransverse`, the half which holds for every
region.

## Main results

* `Skein.RelIsotopic.toDirected`: an isotopy of links of which one respects the directions.
* `Skein.IsRelKauffmanQuadruple.toDirected`, `Skein.IsRelFramingTwist.toDirected`: the relations.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-! ## Isotopies -/

/-- An isotopy of bands that starts at a link which respects the directions of the framed points is
an isotopy of links which respect them. -/
theorem RelBandIsotopic.toDirected (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (h : RelBandIsotopic I N ξ L L') (hL : Directed.IsRelLink I N ξ L) :
    Directed.RelBandIsotopic I N ξ L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  obtain ⟨n', m', b', a', h', hset⟩ := hL
  have hcont : ∀ j, ∀ p ∈ bandRect, ContinuousOn (fun u => a u j p) (Icc 0 1) := fun j p hp' =>
    (ha j).continuousOn.comp (f := fun u : ℝ => (u, p)) (by fun_prop) fun u _ => ⟨mem_univ u, hp'⟩
  obtain ⟨σ, hσ, h1⟩ := FurtherNotions.TransverseEnds.exists_turn_forall_isRelLinkParam hξ hcont
    (fun u hu => (hp u hu).1) h' hset
  refine ⟨n, m, b, fun u j p => a u j (p.1, σ j * p.2), hb, fun j => ?_, h1, ?_, ?_⟩
  · refine (ha j).comp (t := univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, σ j * q.2.2))
      (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq => ⟨mem_univ _, hq.2.1, ?_⟩
    exact abs_le.1 (by rw [abs_mul, hσ, one_mul]; exact abs_le.2 hq.2.2)
  · rw [arcSet_turn _ hσ]
  · rw [arcSet_turn _ hσ]

/-- The ends of an isotopy of links which respect the directions are such links. -/
theorem Directed.RelBandIsotopic.isRelLink {L L' : Set W}
    (h : Directed.RelBandIsotopic I N ξ L L') :
    Directed.IsRelLink I N ξ L ∧ Directed.IsRelLink I N ξ L' := by
  obtain ⟨n, m, b, a, -, -, hp, h0, h1⟩ := h
  exact ⟨⟨n, m, b 0, a 0, hp 0 ⟨le_rfl, zero_le_one⟩, h0⟩,
    n, m, b 1, a 1, hp 1 ⟨zero_le_one, le_rfl⟩, h1⟩

/-- An isotopy of bands read backwards. -/
theorem RelBandIsotopic.reverse {L L' : Set W} (h : RelBandIsotopic I N ξ L L') :
    RelBandIsotopic I N ξ L' L := by
  obtain ⟨n, m, b, a, hb, ha, hp, h0, h1⟩ := h
  refine ⟨n, m, fun u => b (1 - u), fun u => a (1 - u), fun i => ?_, fun j => ?_,
    fun u hu => hp (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · exact (hb i).comp (ContDiff.contMDiff (f := fun q : ℝ × ℝ × ℝ => (1 - q.1, q.2))
      (by fun_prop))
  · exact (ha j).comp (ContDiff.contMDiff (f := fun q : ℝ × ℝ × ℝ => (1 - q.1, q.2))
      (by fun_prop)).contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · simpa only [sub_zero] using h1
  · simpa only [sub_self] using h0

/-- **Isotopic links which respect the directions of the framed points** are isotopic through links
which respect them. -/
theorem RelIsotopic.toDirected (hξ : IsFramedPoints I N ξ) {L L' : DirectedRelLink I N ξ}
    (h : RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩) :
    Directed.RelIsotopic I N ξ L.toDirected L'.toDirected := by
  have key : ∀ K K' : RelLink I N ξ, RelIsotopic I N ξ K K' →
      (Directed.IsRelLink I N ξ K.1 ↔ Directed.IsRelLink I N ξ K'.1) ∧
      ∀ (hK : Directed.IsRelLink I N ξ K.1) (hK' : Directed.IsRelLink I N ξ K'.1),
        Directed.RelIsotopic I N ξ ⟨K.1, hK⟩ ⟨K'.1, hK'⟩ := by
    intro K K' hKK'
    induction hKK' with
    | rel K K' hK =>
      exact ⟨⟨fun h => (hK.toDirected hξ h).isRelLink.2,
        fun h => (hK.reverse.toDirected hξ h).isRelLink.2⟩,
        fun h _ => .rel _ _ (hK.toDirected hξ h)⟩
    | refl K => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm K K' _ ih => exact ⟨ih.1.symm, fun h h' => .symm _ _ (ih.2 h' h)⟩
    | trans K K' K'' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun h h' =>
        .trans _ _ _ (ih.2 h (ih.1.1 h)) (ih'.2 (ih.1.1 h) h')⟩
  exact (key _ _ h).2 L.2.2 L'.2.2

/-! ## Skein relations -/

/-- A strip which is a piece of a rectangle is one of the rectangle turned over. -/
theorem IsArcCrossStrip.turn {X : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → X}
    {φ : EuclideanSpace ℝ (Fin 3) → X} {s : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ s) {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1) :
    IsArcCrossStrip (fun j p => a j (p.1, σ j * p.2)) φ s := by
  obtain ⟨j, t₀, c, e, hc, he, hs⟩ := h
  refine ⟨j, t₀, c, σ j * e, hc, by rw [abs_mul, hσ, he, one_mul], fun t ht u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs t ht u hu
  refine ⟨h1, h2, ?_⟩
  have hsq : σ j * σ j = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  rw [← h3]
  exact congrArg (fun y => a j (t₀ + c * t, y)) (by linear_combination e * u * hsq)

/-- The parametrisation of a link which respects the directions of the framed points may be taken to
respect them, without a change of the strips which are pieces of its bands. -/
theorem exists_isRelLinkParam_of_isRelBandSystem (hξ : IsFramedPoints I N ξ) {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) {φ : EuclideanSpace ℝ (Fin 3) → W}
    {p : (ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (h : ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelBandSystem I N ξ b a ∧ L = bandSet b ∪ arcSet a ∧
      ∀ s, p s → IsCrossStrip b φ s ∨ IsArcCrossStrip a φ s) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ L = bandSet b ∪ arcSet a ∧
      ∀ s, p s → IsCrossStrip b φ s ∨ IsArcCrossStrip a φ s := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, hLe, hs⟩ := h
  obtain ⟨n', m', b', a', h', hset⟩ := hL
  obtain ⟨σ, hσ, h1⟩ := FurtherNotions.TransverseEnds.exists_turn_isRelLinkParam hξ hδ hp h'
    (hLe.symm.trans hset)
  exact ⟨n, m, b, _, h1, by rw [arcSet_turn _ hσ, hLe], fun s hps =>
    (hs s hps).imp_right fun h => h.turn hσ⟩

/-- **Kauffman quadruples of links which respect the directions** are such quadruples for
parametrisations which respect them. -/
theorem IsRelKauffmanQuadruple.toDirected {o : Manifold.Orientation I W} (hξ : IsFramedPoints I N ξ)
    {Lp Lm L0 Li : DirectedRelLink I N ξ} (h : IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1) :
    Directed.IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 := by
  obtain ⟨-, -, φ, hφ, hφN, ⟨n, m, b, a, h1, h2, h3, h4⟩, ⟨n', m', b', a', h1', h2', h3', h4'⟩,
    h⟩ := h
  obtain ⟨_, _, _, _, g1, g2, g⟩ := exists_isRelLinkParam_of_isRelBandSystem hξ Lp.2.2
    (p := fun s => s = overStrip ∨ s = underStrip)
    ⟨n, m, b, a, h1, h2, by rintro s (rfl | rfl); exacts [h3, h4]⟩
  obtain ⟨_, _, _, _, g1', g2', g'⟩ := exists_isRelLinkParam_of_isRelBandSystem hξ Lm.2.2
    (p := fun s => s = oppositeOverStrip ∨ s = oppositeUnderStrip)
    ⟨n', m', b', a', h1', h2', by rintro s (rfl | rfl); exacts [h3', h4']⟩
  exact ⟨L0.2.2, Li.2.2, φ, hφ, hφN,
    ⟨_, _, _, _, g1, g2, g _ (Or.inl rfl), g _ (Or.inr rfl)⟩,
    ⟨_, _, _, _, g1', g2', g' _ (Or.inl rfl), g' _ (Or.inr rfl)⟩, h⟩

/-- **Twists of the framing of links which respect the directions** are such twists for
parametrisations which respect them. -/
theorem IsRelFramingTwist.toDirected {o : Manifold.Orientation I W} (hξ : IsFramedPoints I N ξ)
    {L L' : DirectedRelLink I N ξ} (h : IsRelFramingTwist o N ξ L.1 L'.1) :
    Directed.IsRelFramingTwist o N ξ L.1 L'.1 := by
  obtain ⟨-, φ, hφ, hφN, ⟨n, m, b, a, h1, h2, h3⟩, h⟩ := h
  obtain ⟨_, _, _, _, g1, g2, g⟩ := exists_isRelLinkParam_of_isRelBandSystem hξ L.2.2
    (p := fun s => s = flatStrip) ⟨n, m, b, a, h1, h2, by rintro s rfl; exact h3⟩
  exact ⟨L'.2.2, φ, hφ, hφN, ⟨_, _, _, _, g1, g2, g _ rfl⟩, h⟩

end Skein
