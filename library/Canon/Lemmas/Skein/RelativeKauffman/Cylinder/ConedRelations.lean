/-
The relative Kauffman skein module of the cylinder: the relations between coned links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedSimultaneous
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SqrtSign

/-!
# The relations of the relative Kauffman skein module between coned links

The links of a relation of the relative Kauffman skein module of the cylinder (a Kauffman
quadruple, a twist of the framing, a union with a trivial component) agree outside a coordinate
ball, which is a compact subset of the interior of the cylinder.  The framed points lie outside
this ball, so the links may be made coned near the framed points all in the same way, without
touching the ball: the new links are isotopic to the old ones, link by link, and form a relation
of the same kind between coned links.

## Main results

* `Skein.RelKauffmanCylinder.exists_coned_outside`: simultaneous coning of parametrised links
  that agree outside a closed subset of the interior of the cylinder; inside the set nothing
  changes, and outside it the new link is determined by the old one there.
* `Skein.RelKauffmanCylinder.exists_margin_of_isArcCrossStrip`: a strip of a standard picture
  that is a piece of a band of a link stays one when the rectangles are changed near their ends.
* `Skein.RelKauffmanCylinder.exists_isConedQuadruple`,
  `Skein.RelKauffmanCylinder.exists_isConedTwist`,
  `Skein.RelKauffmanCylinder.exists_isConedTrivialUnion`: the three kinds of relations are, link
  by link, isotopic to relations between coned links.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Coning outside a closed subset of the interior -/

/-- The image of the standard ball under an oriented coordinate ball is closed. -/
theorem isClosed_image_standardBall {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) : IsClosed (φ '' standardBall) :=
  (isCompact_standardBall.image hφ.1.continuous).isClosed

/-- The framed points of the cylinder lie outside every subset of its interior. -/
theorem framedPoint_notMem_of_subset_interior {k : ℕ} {ξ : Fin k → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {B : Set E3} (hBc : B ⊆ interior cyl) (i : Fin k)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ξ i t ∉ B := by
  intro hmem
  have h1 : ξ i t ∈ regionBoundary 𝓘(ℝ, E3) cyl := hξ.2.2.2 i t ht
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
    union_empty] at h1
  exact h1.2 (hBc hmem)

/-- **Simultaneous coning outside a closed subset of the interior.**  Finitely many parametrised
relative links of the cylinder that agree outside a closed subset `B` of its interior are made
coned, to one depth, without any change inside `B` and in the same way outside: there the new
link is obtained from the old one by removing a set `E` and adding a set `NE`, the same for all
the links.  Away from the ends the parametrisations are kept, and each new link is isotopic to
the old one. -/
theorem exists_coned_outside {k : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {B : Set E3} (hB : IsClosed B) (hBc : B ⊆ interior cyl)
    {r : ℕ} {n m : Fin r → ℕ} (b : ∀ l, Fin (n l) → ℝ × ℝ → E3)
    (a : ∀ l, Fin (m l) → ℝ × ℝ → E3)
    (h : ∀ l, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) (a l))
    (hagree : ∀ l l', (bandSet (b l) ∪ arcSet (a l)) \ B = (bandSet (b l') ∪ arcSet (a l')) \ B)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (ε : ℝ) (E NE : Set E3) (a' : ∀ l, Fin (m l) → ℝ × ℝ → E3), 0 < ε ∧
      ∀ l, IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b l) (a' l) ∧ IsConed ε (a' l) ∧
        (∀ j s t, η₀ ≤ s → s ≤ 1 - η₀ → |t| ≤ 1 → a' l j (s, t) = a l j (s, t)) ∧
        (bandSet (b l) ∪ arcSet (a' l)) ∩ B = (bandSet (b l) ∪ arcSet (a l)) ∩ B ∧
        (bandSet (b l) ∪ arcSet (a' l)) \ B = ((bandSet (b l) ∪ arcSet (a l)) \ B) \ E ∪ NE ∧
        Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (bandSet (b l) ∪ arcSet (a l))
          (bandSet (b l) ∪ arcSet (a' l)) := by
  obtain ⟨ε, E, NE, a', hε, hE, hNE, H⟩ := exists_coned_simultaneous ξ hξ hside hB.isOpen_compl
    (fun i t ht => framedPoint_notMem_of_subset_interior hξ hBc i ht) b a h
    (fun l l' => by rw [← sdiff_eq, ← sdiff_eq]; exact hagree l l') hη₀
  refine ⟨ε, E, NE, a', hε, fun l => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := H l
  refine ⟨h1, h2, h3, ?_, ?_, h5⟩
  · rw [h4]
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩ | hx, hxB⟩
      · exact ⟨hx, hxB⟩
      · exact absurd hxB (hNE hx)
    · rintro ⟨hx, hxB⟩
      exact ⟨Or.inl ⟨hx, fun hxE => hE hxE hxB⟩, hxB⟩
  · rw [h4]
    ext x
    constructor
    · rintro ⟨⟨hx, hxE⟩ | hx, hxB⟩
      · exact Or.inl ⟨⟨hx, hxB⟩, hxE⟩
      · exact Or.inr hx
    · rintro (⟨⟨hx, hxB⟩, hxE⟩ | hx)
      · exact ⟨Or.inl ⟨hx, hxE⟩, hxB⟩
      · exact ⟨Or.inr hx, hNE hx⟩

/-! ## The strips of a picture survive a change of the rectangles near their ends -/

/-- **A strip of a picture keeps away from the ends of the rectangles.**  If a strip of a standard
picture, seen through a map `φ` that carries the standard ball into the interior of the cylinder,
is a piece cut across a band of a parametrised relative link, then there is a positive margin such
that the strip is a piece cut across a band of every parametrisation with the same annuli whose
rectangles are the same as before, except for parameters closer to the ends than the margin. -/
theorem exists_margin_of_isArcCrossStrip {k : ℕ} {ξ : Fin k → ℝ → E3} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    {φ : E3 → E3} (hφc : φ '' standardBall ⊆ interior cyl) {σ : ℝ × ℝ → E3}
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall)
    (hs : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a' : Fin m → ℝ × ℝ → E3,
      (∀ j s t, δ ≤ s → s ≤ 1 - δ → |t| ≤ 1 → a' j (s, t) = a j (s, t)) →
        IsCrossStrip b φ σ ∨ IsArcCrossStrip a' φ σ := by
  rcases hs with hs | ⟨j, t₀, c, e, hc, he, hst⟩
  · exact ⟨1, one_pos, fun _ _ => Or.inl hs⟩
  -- the parameter of the rectangle is never `0` or `1` along the strip
  have hne : ∀ t ∈ Icc (-3 : ℝ) 3, 0 < t₀ + c * t ∧ t₀ + c * t < 1 := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2, h3⟩ := hst t ht 0 h0
    have hp : ((t₀ + c * t, e * 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨h1, h2⟩, by simp⟩
    have hint : a j (t₀ + c * t, e * 0) ∈ interior cyl := by
      rw [h3]
      exact hφc (mem_image_of_mem φ (hσ t ht 0 h0))
    have hnb : a j (t₀ + c * t, e * 0) ∉ regionBoundary 𝓘(ℝ, E3) cyl := by
      rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
        union_empty]
      exact fun hf => hf.2 hint
    have hiff := (h.2.2.2.2.2.2.1 j _ hp).2
    have h01 : ¬ (t₀ + c * t = 0 ∨ t₀ + c * t = 1) := fun h' => hnb (hiff.2 h')
    exact ⟨lt_of_le_of_ne h1 fun h' => h01 (Or.inl h'.symm),
      lt_of_le_of_ne h2 fun h' => h01 (Or.inr h')⟩
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have h3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  obtain ⟨hp1, hp2⟩ := hne 3 h3
  obtain ⟨hq1, hq2⟩ := hne (-3) h3'
  refine ⟨min (min (t₀ + c * 3) (t₀ + c * (-3))) (min (1 - (t₀ + c * 3)) (1 - (t₀ + c * (-3)))),
    lt_min (lt_min hp1 hq1) (lt_min (by linarith) (by linarith)), fun a' ha' => Or.inr ?_⟩
  refine ⟨j, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h1, h2, h4⟩ := hst t ht s hs
  refine ⟨h1, h2, ?_⟩
  have hlow : min (min (t₀ + c * 3) (t₀ + c * (-3))) (min (1 - (t₀ + c * 3))
      (1 - (t₀ + c * (-3)))) ≤ t₀ + c * t := by
    rcases le_total 0 c with hc0 | hc0
    · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 ht.1 : (0 : ℝ) ≤ t - (-3))]
    · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hc0 (sub_nonpos.2 ht.2 : t - 3 ≤ 0)]
  have hhigh : t₀ + c * t ≤ 1 - min (min (t₀ + c * 3) (t₀ + c * (-3))) (min (1 - (t₀ + c * 3))
      (1 - (t₀ + c * (-3)))) := by
    rcases le_total 0 c with hc0 | hc0
    · have : min (min (t₀ + c * 3) (t₀ + c * (-3))) (min (1 - (t₀ + c * 3))
          (1 - (t₀ + c * (-3)))) ≤ 1 - (t₀ + c * 3) :=
        (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 ht.2 : (0 : ℝ) ≤ 3 - t)]
    · have : min (min (t₀ + c * 3) (t₀ + c * (-3))) (min (1 - (t₀ + c * 3))
          (1 - (t₀ + c * (-3)))) ≤ 1 - (t₀ + c * (-3)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hc0 (by linarith [ht.1] : -3 - t ≤ 0)]
  have habs : |e * s| ≤ 1 := by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  rw [ha' j _ _ hlow hhigh habs]
  exact h4

/-! ## The three relations -/

/-- **Every Kauffman quadruple of relative links is, link by link, isotopic to a coned
one.**  The four links are coned simultaneously outside the image of the ball, a closed subset
of the interior of the cylinder, and so little is changed near the ends of the rectangles that
the strips of the two crossings stay pieces of bands. -/
theorem exists_isConedQuadruple (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {Lp Lm L0 Li : Set E3}
    (h : Directed.IsRelKauffmanQuadruple o cyl ξ Lp Lm L0 Li) :
    ∃ (ε : ℝ) (Lp' Lm' L0' Li' : Set E3), 0 < ε ∧ IsConedQuadruple o ξ ε Lp' Lm' L0' Li' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lp Lp' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lm Lm' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L0 L0' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Li Li' := by
  obtain ⟨⟨n0, m0, b0, a0, h0, rfl⟩, ⟨ni, mi, bi, ai, hi, rfl⟩, φ, hφ, hφc,
    ⟨np, mp, bp, ap, hp, rfl, hpo, hpu⟩, ⟨nm, mm, bm, am, hm, rfl, hmo, hmu⟩,
    ep, em, e0, ei, dm, d0, di⟩ := h
  -- the margins of the four strips
  obtain ⟨δ₁, hδ₁, s₁⟩ := exists_margin_of_isArcCrossStrip hp hφc
    (fun t ht s hs => overStrip_mem_standardBall ⟨ht, hs⟩) hpo
  obtain ⟨δ₂, hδ₂, s₂⟩ := exists_margin_of_isArcCrossStrip hp hφc
    (fun t ht s hs => underStrip_mem_standardBall ⟨ht, hs⟩) hpu
  obtain ⟨δ₃, hδ₃, s₃⟩ := exists_margin_of_isArcCrossStrip hm hφc
    (fun t ht s hs => oppositeOverStrip_mem_standardBall ht hs) hmo
  obtain ⟨δ₄, hδ₄, s₄⟩ := exists_margin_of_isArcCrossStrip hm hφc
    (fun t ht s hs => oppositeUnderStrip_mem_standardBall ht hs) hmu
  have e₁ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e₃ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have e₄ : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  -- the four parametrisations as one family
  let q : Fin 4 → Σ n m : ℕ, (Fin n → ℝ × ℝ → E3) × (Fin m → ℝ × ℝ → E3) :=
    ![⟨np, mp, bp, ap⟩, ⟨nm, mm, bm, am⟩, ⟨n0, m0, b0, a0⟩, ⟨ni, mi, bi, ai⟩]
  have key : ∀ l, (bandSet (q l).2.2.1 ∪ arcSet (q l).2.2.2) \ φ '' standardBall =
      (bandSet bp ∪ arcSet ap) \ φ '' standardBall := by
    intro l
    fin_cases l
    exacts [rfl, dm.symm, d0.symm, di.symm]
  obtain ⟨ε, E, NE, a', hε, H⟩ := exists_coned_outside ξ hξ hside
    (isClosed_image_standardBall hφ) hφc (fun l => (q l).2.2.1) (fun l => (q l).2.2.2)
    (by intro l; fin_cases l; exacts [hp, hm, h0, hi])
    (fun l l' => (key l).trans (key l').symm) (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
  obtain ⟨Hp1, Hp2, Hp3, Hp4, Hp5, Hp6⟩ := H 0
  obtain ⟨Hm1, Hm2, Hm3, Hm4, Hm5, Hm6⟩ := H 1
  obtain ⟨H01, H02, -, H04, H05, H06⟩ := H 2
  obtain ⟨Hi1, Hi2, -, Hi4, Hi5, Hi6⟩ := H 3
  refine ⟨ε, _, _, _, _, hε, ⟨⟨n0, m0, b0, a' 2, H01, H02, rfl⟩, ⟨ni, mi, bi, a' 3, Hi1, Hi2, rfl⟩,
    φ, hφ, hφc, ⟨np, mp, bp, a' 0, Hp1, Hp2, rfl, ?_, ?_⟩,
    ⟨nm, mm, bm, a' 1, Hm1, Hm2, rfl, ?_, ?_⟩, Hp4.trans ep, Hm4.trans em, H04.trans e0,
    Hi4.trans ei, ?_, ?_, ?_⟩, Hp6, Hm6, H06, Hi6⟩
  · exact s₁ _ fun j s t hs hs' ht => Hp3 j s t (e₁.trans hs) (by linarith) ht
  · exact s₂ _ fun j s t hs hs' ht => Hp3 j s t (e₂.trans hs) (by linarith) ht
  · exact s₃ _ fun j s t hs hs' ht => Hm3 j s t (e₃.trans hs) (by linarith) ht
  · exact s₄ _ fun j s t hs hs' ht => Hm3 j s t (e₄.trans hs) (by linarith) ht
  · exact Hp5.trans ((congrArg (fun S => S \ E ∪ NE) dm).trans Hm5.symm)
  · exact Hp5.trans ((congrArg (fun S => S \ E ∪ NE) d0).trans H05.symm)
  · exact Hp5.trans ((congrArg (fun S => S \ E ∪ NE) di).trans Hi5.symm)

/-- **Every twist of the framing of a relative link is, link by link, isotopic to a twist
between coned links.**  The two links are coned simultaneously outside the image of the ball, and
so little is changed near the ends of the rectangles that the flat strip stays a piece of a
band. -/
theorem exists_isConedTwist (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {L L' : Set E3}
    (h : Directed.IsRelFramingTwist o cyl ξ L L') :
    ∃ (ε : ℝ) (K K' : Set E3), 0 < ε ∧ IsConedTwist o ξ ε K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' := by
  obtain ⟨⟨n', m', b', a₁, h', rfl⟩, φ, hφ, hφc, ⟨n, m, b, a, hp, rfl, hst⟩, e, e', d⟩ := h
  obtain ⟨δ, hδ, s₁⟩ := exists_margin_of_isArcCrossStrip hp hφc
    (fun t ht s hs => flatStrip_mem_standardBall ht hs) hst
  -- the two parametrisations as one family
  let q : Fin 2 → Σ n m : ℕ, (Fin n → ℝ × ℝ → E3) × (Fin m → ℝ × ℝ → E3) :=
    ![⟨n, m, b, a⟩, ⟨n', m', b', a₁⟩]
  have key : ∀ l, (bandSet (q l).2.2.1 ∪ arcSet (q l).2.2.2) \ φ '' standardBall =
      (bandSet b ∪ arcSet a) \ φ '' standardBall := by
    intro l
    fin_cases l
    exacts [rfl, d.symm]
  obtain ⟨ε, E, NE, a', hε, H⟩ := exists_coned_outside ξ hξ hside
    (isClosed_image_standardBall hφ) hφc (fun l => (q l).2.2.1) (fun l => (q l).2.2.2)
    (by intro l; fin_cases l; exacts [hp, h'])
    (fun l l' => (key l).trans (key l').symm) hδ
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := H 0
  obtain ⟨G1, G2, -, G4, G5, G6⟩ := H 1
  exact ⟨ε, _, _, hε, ⟨⟨n', m', b', a' 1, G1, G2, rfl⟩, φ, hφ, hφc,
    ⟨n, m, b, a' 0, H1, H2, rfl, s₁ _ H3⟩, H4.trans e, G4.trans e',
    H5.trans ((congrArg (fun S => S \ E ∪ NE) d).trans G5.symm)⟩, H6, G6⟩

/-- Two sets that agree outside a set `B`, and inside `B` with a set `L` and with its union with
a subset `A` of `B`, differ by `A`. -/
theorem eq_union_of_inter_eq_of_diff_eq {X : Type*} {B A L L' K K' : Set X} (hA : A ⊆ B)
    (hL : L' = L ∪ A) (hK : K ∩ B = L ∩ B) (hK' : K' ∩ B = L' ∩ B) (hout : K \ B = K' \ B) :
    K' = K ∪ A := by
  ext x
  by_cases hx : x ∈ B
  · have h1 : x ∈ K' ↔ x ∈ L' :=
      ⟨fun h => ((Set.ext_iff.1 hK' x).1 ⟨h, hx⟩).1, fun h => ((Set.ext_iff.1 hK' x).2 ⟨h, hx⟩).1⟩
    have h2 : x ∈ K ↔ x ∈ L :=
      ⟨fun h => ((Set.ext_iff.1 hK x).1 ⟨h, hx⟩).1, fun h => ((Set.ext_iff.1 hK x).2 ⟨h, hx⟩).1⟩
    rw [h1, hL, mem_union, mem_union, h2]
  · have h1 : x ∈ K' ↔ x ∈ K :=
      ⟨fun h => ((Set.ext_iff.1 hout x).2 ⟨h, hx⟩).1, fun h => ((Set.ext_iff.1 hout x).1 ⟨h, hx⟩).1⟩
    rw [h1, mem_union, or_iff_left fun h => hx (hA h)]

/-- **Every union of a relative link with a trivial component is, link by link, isotopic
to such a union of coned links.**  The two links are coned simultaneously outside the image of
the ball, which contains the trivial component and misses the link. -/
theorem exists_isConedTrivialUnion (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {k : ℕ}
    (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) {L L' : Set E3}
    (h : Directed.IsRelTrivialUnion o cyl ξ L L') :
    ∃ (ε : ℝ) (K K' : Set E3), 0 < ε ∧ IsConedTrivialUnion o ξ ε K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' := by
  obtain ⟨⟨n, m, b, a, hp, rfl⟩, ⟨n', m', b', a₁, h', rfl⟩, φ, hφ, hφc, hdisj, hun⟩ := h
  have hA : φ '' standardAnnulus ⊆ φ '' standardBall :=
    image_mono standardAnnulus_subset_standardBall
  have d : (bandSet b ∪ arcSet a) \ φ '' standardBall =
      (bandSet b' ∪ arcSet a₁) \ φ '' standardBall := by
    ext x
    rw [hun]
    exact ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩,
      fun hx => ⟨hx.1.resolve_right fun hxA => hx.2 (hA hxA), hx.2⟩⟩
  -- the two parametrisations as one family
  let q : Fin 2 → Σ n m : ℕ, (Fin n → ℝ × ℝ → E3) × (Fin m → ℝ × ℝ → E3) :=
    ![⟨n, m, b, a⟩, ⟨n', m', b', a₁⟩]
  have key : ∀ l, (bandSet (q l).2.2.1 ∪ arcSet (q l).2.2.2) \ φ '' standardBall =
      (bandSet b ∪ arcSet a) \ φ '' standardBall := by
    intro l
    fin_cases l
    exacts [rfl, d.symm]
  obtain ⟨ε, E, NE, a', hε, H⟩ := exists_coned_outside ξ hξ hside
    (isClosed_image_standardBall hφ) hφc (fun l => (q l).2.2.1) (fun l => (q l).2.2.2)
    (by intro l; fin_cases l; exacts [hp, h'])
    (fun l l' => (key l).trans (key l').symm) one_pos
  obtain ⟨H1, H2, -, H4, H5, H6⟩ := H 0
  obtain ⟨G1, G2, -, G4, G5, G6⟩ := H 1
  refine ⟨ε, _, _, hε, ⟨⟨n, m, b, a' 0, H1, H2, rfl⟩, ⟨n', m', b', a' 1, G1, G2, rfl⟩, φ, hφ, hφc,
    ?_, ?_⟩, H6, G6⟩
  · exact disjoint_iff_inter_eq_empty.2 ((inter_comm _ _).trans
      (H4.trans ((inter_comm _ _).trans (disjoint_iff_inter_eq_empty.1 hdisj))))
  · exact eq_union_of_inter_eq_of_diff_eq hA hun H4 G4
      (H5.trans ((congrArg (fun S => S \ E ∪ NE) d).trans G5.symm))

end RelKauffmanCylinder

end Skein
