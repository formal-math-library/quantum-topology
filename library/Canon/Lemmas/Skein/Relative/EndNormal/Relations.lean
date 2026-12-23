/-
The two skein relations for relative framed links, made collared at one end by end families.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.EndFamily

/-!
# The skein relations for collared links

The surgery which makes an end of a parametrised relative framed link a collar
(`Skein.IsRelLinkParam.exists_endSurgery_pair`) can be done off a given coordinate ball, at the
same time for all links which agree with the given one off the ball.  So the links of a skein
relation can be made collared without leaving the relation:

* `Skein.Directed.IsRelTrivialUnion.exists_isEndFamily_isCollaredAt`: a link and its union with a
  trivial framed knot are joined by end families to collared links of which the second is the union
  of the first with the trivial framed knot;
* `Skein.IsOrientedBall.exists_isEndFamily_isCollaredAt`: the three links of a skein triple are
  joined by end families to collared links which are a crossing and its two smoothings in the
  same ball.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The union with a trivial knot, made collared.**  Let `(b, a)` and `(b', a')` parametrise
relative framed links of which the second is the union of the first with a trivial framed knot,
each with an end on the framed point `ξ i`, and let `G` be a collar of the piece `[c, 1]` of
`ξ i`.  Then the two parametrisations are joined by end families to parametrisations which are
collared at `ξ i` over `[c₁, 1]`, to one depth, and the link of the second is again the union
of the link of the first with a trivial framed knot. -/
theorem Directed.IsRelTrivialUnion.exists_isEndFamily_isCollaredAt (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {o : Manifold.Orientation I W}
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (hp' : IsRelLinkParam I univ ξ b' a') {j' : Fin m'} {e' : Bool}
    (hje' : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j') e' (0, t) = ξ i t)
    (h : Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a')) :
    ∃ (ε : ℝ) (R R' : ℝ → ℝ × ℝ → W), 0 < ε ∧ IsEndFamily I ξ b a j e R ∧
      IsEndFamily I ξ b' a' j' e' R' ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a j (R 1)) j e ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a' j' (R' 1)) j' e' ∧
      Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet (Function.update a j (R 1)))
        (bandSet b' ∪ arcSet (Function.update a' j' (R' 1))) := by
  obtain ⟨-, -, φ, hφ, hφN, hdisj, hL'⟩ := h
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAB : φ '' standardAnnulus ⊆ φ '' standardBall :=
    image_mono standardAnnulus_subset_standardBall
  -- off the ball the two links agree
  have hLV : (bandSet b' ∪ arcSet a') ∩ (φ '' standardBall)ᶜ =
      (bandSet b ∪ arcSet a) ∩ (φ '' standardBall)ᶜ := by
    rw [hL', union_inter_distrib_right]
    exact union_eq_left.2 fun x hx => absurd (hAB hx.1) hx.2
  obtain ⟨ε, Z, Y, R, R', -, hε, hZ, hY, hR, hR', -, hc, hc', -, hs, hs', -, -⟩ :=
    hp.exists_endSurgery_pair hξ hG hcc hje hφ.isOpen_compl_image
      (fun t ht => hξ.notMem_image_standardBall hφ hφN i ht) hp' hje' hLV hp' hje' hLV
  refine ⟨ε, R, R', hε, hR, hR', hc, hc', ⟨n, m, b, _, hR.1.2.2 1 h01, rfl⟩,
    ⟨n', m', b', _, hR'.1.2.2 1 h01, rfl⟩, φ, hφ, hφN, ?_, ?_⟩
  · rw [hs, Set.disjoint_left]
    rintro x hx (⟨hxL, -⟩ | hxY)
    · exact Set.disjoint_left.1 hdisj hx hxL
    · exact hY hxY hx
  · rw [hs', hs, hL']
    ext x
    constructor
    · rintro (⟨hx | hx, hxZ⟩ | hx)
      · exact Or.inl (Or.inl ⟨hx, hxZ⟩)
      · exact Or.inr hx
      · exact Or.inl (Or.inr hx)
    · rintro ((⟨hx, hxZ⟩ | hx) | hx)
      · exact Or.inl ⟨Or.inl hx, hxZ⟩
      · exact Or.inr hx
      · exact Or.inl ⟨Or.inr hx, fun hxZ => hZ hxZ (hAB hx)⟩

/-- **A skein triple, made collared.**  Let `(b, a)`, `(b₀, a₀)` and `(b₁, a₁)` parametrise
relative framed links which are a crossing and its two smoothings in the coordinate ball `φ`,
the strips of the crossing being cut across the bands of `(b, a)`; let each parametrisation
have an end on the framed point `ξ i`, and let `G` be a collar of the piece `[c, 1]` of `ξ i`.
Then the three parametrisations are joined by end families to parametrisations which are
collared at `ξ i` over `[c₁, 1]`, to one depth, and which are again a crossing, with the same
strips, and its two smoothings in the ball `φ`. -/
theorem IsOrientedBall.exists_isEndFamily_isCollaredAt (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hp : IsRelLinkParam I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    (hover : IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    {n₀ m₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → W} {a₀ : Fin m₀ → ℝ × ℝ → W}
    (hp₀ : IsRelLinkParam I univ ξ b₀ a₀) {j₀ : Fin m₀} {e₀ : Bool}
    (hje₀ : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₀ j₀) e₀ (0, t) = ξ i t)
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W} {a₁ : Fin m₁ → ℝ × ℝ → W}
    (hp₁ : IsRelLinkParam I univ ξ b₁ a₁) {j₁ : Fin m₁} {e₁ : Bool}
    (hje₁ : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j₁) e₁ (0, t) = ξ i t)
    (h1 : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (h2 : (bandSet b₀ ∪ arcSet a₀) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (h3 : (bandSet b₁ ∪ arcSet a₁) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (h4 : (bandSet b ∪ arcSet a) \ φ '' standardBall =
      (bandSet b₀ ∪ arcSet a₀) \ φ '' standardBall)
    (h5 : (bandSet b ∪ arcSet a) \ φ '' standardBall =
      (bandSet b₁ ∪ arcSet a₁) \ φ '' standardBall) :
    ∃ (ε : ℝ) (R R₀ R₁ : ℝ → ℝ × ℝ → W), 0 < ε ∧ IsEndFamily I ξ b a j e R ∧
      IsEndFamily I ξ b₀ a₀ j₀ e₀ R₀ ∧ IsEndFamily I ξ b₁ a₁ j₁ e₁ R₁ ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a j (R 1)) j e ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a₀ j₀ (R₀ 1)) j₀ e₀ ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (Function.update a₁ j₁ (R₁ 1)) j₁ e₁ ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip (Function.update a j (R 1)) φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨
        IsArcCrossStrip (Function.update a j (R 1)) φ underStrip) ∧
      (bandSet b ∪ arcSet (Function.update a j (R 1))) ∩ φ '' standardBall =
        φ '' (crossingTangle ∩ standardBall) ∧
      (bandSet b₀ ∪ arcSet (Function.update a₀ j₀ (R₀ 1))) ∩ φ '' standardBall =
        φ '' (zeroSmoothing ∩ standardBall) ∧
      (bandSet b₁ ∪ arcSet (Function.update a₁ j₁ (R₁ 1))) ∩ φ '' standardBall =
        φ '' (inftySmoothing ∩ standardBall) ∧
      (bandSet b ∪ arcSet (Function.update a j (R 1))) \ φ '' standardBall =
        (bandSet b₀ ∪ arcSet (Function.update a₀ j₀ (R₀ 1))) \ φ '' standardBall ∧
      (bandSet b ∪ arcSet (Function.update a j (R 1))) \ φ '' standardBall =
        (bandSet b₁ ∪ arcSet (Function.update a₁ j₁ (R₁ 1))) \ φ '' standardBall := by
  have hφN : φ '' standardBall ⊆ interior (univ : Set W) := by
    rw [interior_univ]
    exact subset_univ _
  obtain ⟨ε, Z, Y, R, R₀, R₁, hε, hZ, hY, hR, hR₀, hR₁, hc, hc₀, hc₁, hs, hs₀, hs₁, hRV⟩ :=
    hp.exists_endSurgery_pair hξ hG hcc hje hφ.isOpen_compl_image
      (fun t ht => hξ.notMem_image_standardBall hφ hφN i ht) hp₀ hje₀
      (by rw [← sdiff_eq, ← sdiff_eq, h4]) hp₁ hje₁ (by rw [← sdiff_eq, ← sdiff_eq, h5])
  -- the surgery changes nothing in the ball
  have hinter : ∀ L : Set W, ((L \ Z) ∪ Y) ∩ φ '' standardBall = L ∩ φ '' standardBall := by
    intro L
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩ | hx, hxB⟩
      · exact ⟨hx, hxB⟩
      · exact absurd hxB (hY hx)
    · rintro ⟨hx, hxB⟩
      exact ⟨Or.inl ⟨hx, fun hxZ => hZ hxZ hxB⟩, hxB⟩
  have hdiff : ∀ L : Set W, ((L \ Z) ∪ Y) \ φ '' standardBall =
      ((L \ φ '' standardBall) \ Z) ∪ Y := by
    intro L
    ext x
    constructor
    · rintro ⟨⟨hx, hxZ⟩ | hx, hxB⟩
      · exact Or.inl ⟨⟨hx, hxB⟩, hxZ⟩
      · exact Or.inr hx
    · rintro (⟨⟨hx, hxB⟩, hxZ⟩ | hx)
      · exact ⟨Or.inl ⟨hx, hxZ⟩, hxB⟩
      · exact ⟨Or.inr hx, hY hx⟩
  have hfix : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ φ '' standardBall →
      R 1 q = a j q := fun q hq hqB => hRV q hq fun hqV => hqV hqB
  refine ⟨ε, R, R₀, R₁, hε, hR, hR₀, hR₁, hc, hc₀, hc₁,
    hover.imp_right fun h => h.update hfix fun p hp' => overStrip_mem_standardBall hp',
    hunder.imp_right fun h => h.update hfix fun p hp' => underStrip_mem_standardBall hp',
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hinter, h1]
  · rw [hs₀, hinter, h2]
  · rw [hs₁, hinter, h3]
  · rw [hs, hs₀, hdiff, hdiff, h4]
  · rw [hs, hs₁, hdiff, hdiff, h5]

end Skein
