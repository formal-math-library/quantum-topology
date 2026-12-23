/-
The cylinder: relative links may be taken straight near the framed points.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedRelations
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Straighten

/-!
# Straight-ended links and isotopy classes

Let the framed points of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` lie on its wall, away from the
plane `y = 0` and from the two faces.  Then what holds for links coned near the framed points
holds for links that are straight near them, because an automorphism of the cylinder, isotopic to
the identity, carries the cones over the framed points to chords (`exists_straightening`):

* `exists_isStraightLink`: every relative link is isotopic to a straight-ended one;
* `exists_eqvGen_straightStep`: two straight-ended relative links with the same isotopy class are
  joined by a chain of families of relative links all straight to one positive depth;
* `exists_isStraightQuadruple`, `exists_isStraightTwist`, `exists_isStraightTrivialUnion`: the
  links of every relation are isotopic to straight-ended links in the same relation.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The straightening maps of a system of framed points -/

/-- Finitely many continuous positive functions on `[-1, 1]` have a common positive lower
bound. -/
theorem exists_pos_forall_le_of_continuousOn {k : ℕ} (f : Fin k → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-1 : ℝ) 1))
    (hpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < f i t) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ f i t := by
  have hne : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.2 (by norm_num)
  have hmin : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ f i t := by
    intro i
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hf i)
    exact ⟨f i t₀, hpos i t₀ ht₀, fun t ht => hmin ht⟩
  choose m hm0 hm using hmin
  obtain ⟨c, hc, hcm⟩ := exists_pos_le_of_finite m hm0
  exact ⟨c, hc, fun i t ht => (hcm i).trans (hm i t ht)⟩

/-- Framed points on the wall that avoid the plane `y = 0` and the two faces stay at a positive
distance from them. -/
theorem exists_bounds {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hy : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 ≠ 0)
    (hz : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ξ i t 2 ∧ ξ i t 2 < 1) :
    ∃ y₀ h : ℝ, 0 < y₀ ∧ y₀ ≤ 1 ∧ 0 < h ∧ h < 1 / 4 ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, y₀ ≤ |ξ i t 1| ∧ |ξ i t 2 - 1 / 2| ≤ 1 / 2 - 2 * h := by
  have hc : ∀ i, ContinuousOn (ξ i) (Icc (-1 : ℝ) 1) := fun i => (hξ.1 i).continuousOn
  have hc1 : Continuous fun p : E3 => p 1 := by fun_prop
  have hc2 : Continuous fun p : E3 => p 2 := by fun_prop
  obtain ⟨c₁, hc₁, hb₁⟩ := exists_pos_forall_le_of_continuousOn (fun i t => |ξ i t 1|)
    (fun i => ContinuousOn.abs (hc1.comp_continuousOn (hc i)))
    (fun i t ht => abs_pos.2 (hy i t ht))
  obtain ⟨c₂, hc₂, hb₂⟩ := exists_pos_forall_le_of_continuousOn
    (fun i t => min (ξ i t 2) (1 - ξ i t 2))
    (fun i => ContinuousOn.inf (hc2.comp_continuousOn (hc i))
      (continuousOn_const.sub (hc2.comp_continuousOn (hc i))))
    (fun i t ht => lt_min (hz i t ht).1 (by linarith [(hz i t ht).2]))
  refine ⟨min c₁ 1, min (c₂ / 2) (1 / 8), lt_min hc₁ one_pos, min_le_right _ _,
    lt_min (by positivity) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun i t ht => ⟨(min_le_left _ _).trans (hb₁ i t ht), ?_⟩⟩
  have h1 := hb₂ i t ht
  have h2 : min (c₂ / 2) (1 / 8) ≤ c₂ / 2 := min_le_left _ _
  have h3 : c₂ ≤ ξ i t 2 := h1.trans (min_le_left _ _)
  have h4 : c₂ ≤ 1 - ξ i t 2 := h1.trans (min_le_right _ _)
  rw [abs_le]
  constructor <;> linarith

/-- **The straightening maps of a system of framed points.**  For every small depth `d` there is
a smooth family `Θ u` of automorphisms of the cylinder fixing the framed points, which begins
with the identity and ends with a map carrying the cones over the framed points, to the depth
`d`, to chords. -/
theorem exists_straightening {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    (hy : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 ≠ 0)
    (hz : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ξ i t 2 ∧ ξ i t 2 < 1) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioc (0 : ℝ) d₀, ∃ Θ : ℝ → E3 → E3,
      ContDiff ℝ ∞ (fun x : ℝ × E3 => Θ x.1 x.2) ∧ (∀ u, IsCylAut (Θ u)) ∧
      (∀ u, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ u (ξ i t) = ξ i t) ∧ (∀ p, Θ 0 p = p) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
        Θ 1 (coneArc (ξ i t) s) = chordPoint s (ξ i t) := by
  obtain ⟨y₀, h, hy₀, hy₁, h0, h1, hb⟩ := exists_bounds hξ hy hz
  have hc : 0 < h * (1 - 3 * h) * y₀ ^ 2 := by
    have : 0 < 1 - 3 * h := by linarith
    positivity
  refine ⟨h * (1 - 3 * h) * y₀ ^ 2 / 2880, by positivity, fun d hd => ?_⟩
  have hsmall : 1440 * d < h * (1 - 3 * h) * y₀ ^ 2 := by
    have := hd.2
    rw [le_div_iff₀ (by norm_num)] at this
    linarith [hd.1]
  have hd4 : d ≤ 1 / 4 := by
    have := le_half_of_small hy₀ hy₁ h0 h1 hsmall
    linarith
  have hmem : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => coneToChord y₀ h d (Real.smoothTransition u), contDiff_coneToChord y₀ h hd.1 hd4,
    fun u => isCylAut_coneToChord hy₀ hy₁ h0 h1 hd.1 hsmall (hmem u),
    fun u i t ht => coneToChord_of_wall y₀ h d _ (hside i t ht), fun p => ?_, fun i t ht s hs => ?_⟩
  · show coneToChord y₀ h d (Real.smoothTransition 0) p = p
    rw [Real.smoothTransition.zero]
    exact coneToChord_zero y₀ h d p
  · show coneToChord y₀ h d (Real.smoothTransition 1) (coneArc (ξ i t) s) = chordPoint s (ξ i t)
    rw [Real.smoothTransition.one]
    exact coneToChord_coneArc hy₀ h0 h1 hd.1 hd4 (hside i t ht) (hb i t ht).1 (hb i t ht).2 hs

/-! ## Cones and chords under a straightening map -/

/-- A map that carries the cones over the framed points to chords carries rectangles coned near
their ends to rectangles straight near their ends. -/
theorem isStraight_comp {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3} {d ε : ℝ} (hdε : d ≤ ε)
    (hΘ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ (coneArc (ξ i t) s) = chordPoint s (ξ i t))
    {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (hc : IsConed ε a) :
    IsStraight d fun j p => Θ (a j p) := by
  intro j s hs t ht
  obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
  have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) d := ⟨le_rfl, hs.1.trans hs.2⟩
  have hfix : ∀ i', ∀ t' ∈ Icc (-1 : ℝ) 1, Θ (ξ i' t') = ξ i' t' := by
    intro i' t' ht'
    have := hΘ i' t' ht' 0 h0
    rwa [coneArc_zero, chordPoint_zero] at this
  obtain ⟨c1, c2⟩ := hc j s ⟨hs.1, hs.2.trans hdε⟩ t ht
  constructor
  · show Θ (a j (s, t)) = chordPoint s (Θ (a j (0, t)))
    rw [c1, (hi t ht).1, hΘ i _ hnt s hs, hfix i _ hnt]
  · show Θ (a j (1 - s, t)) = chordPoint s (Θ (a j (1, t)))
    rw [c2, (hi t ht).2, hΘ i' t ht s hs, hfix i' t ht]

/-- A map that carries the chords over the framed points to cones carries rectangles straight
near their ends to rectangles coned near their ends. -/
theorem isConed_comp {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ' : E3 → E3} {d ε : ℝ} (hdε : d ≤ ε)
    (hΘ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ' (chordPoint s (ξ i t)) = coneArc (ξ i t) s)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (hc : IsStraight ε a) :
    IsConed d fun j p => Θ' (a j p) := by
  intro j s hs t ht
  obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
  have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) d := ⟨le_rfl, hs.1.trans hs.2⟩
  have hfix : ∀ i', ∀ t' ∈ Icc (-1 : ℝ) 1, Θ' (ξ i' t') = ξ i' t' := by
    intro i' t' ht'
    have := hΘ' i' t' ht' 0 h0
    rwa [coneArc_zero, chordPoint_zero] at this
  obtain ⟨c1, c2⟩ := hc j s ⟨hs.1, hs.2.trans hdε⟩ t ht
  constructor
  · show Θ' (a j (s, t)) = coneArc (Θ' (a j (0, t))) s
    rw [c1, (hi t ht).1, hΘ' i _ hnt s hs, hfix i _ hnt]
  · show Θ' (a j (1 - s, t)) = coneArc (Θ' (a j (1, t))) s
    rw [c2, (hi t ht).2, hΘ' i' t ht s hs, hfix i' t ht]

/-- A coned link is carried to a straight-ended link. -/
theorem IsConedLink.isStraightLink_image {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3}
    (hΘ : IsCylAut Θ) {d ε : ℝ} (hdε : d ≤ ε) (hd : 0 ≤ d)
    (hs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ (coneArc (ξ i t) s) = chordPoint s (ξ i t)) {L : Set E3} (hL : IsConedLink ξ ε L) :
    IsStraightLink ξ d (Θ '' L) := by
  obtain ⟨n, m, b, a, hp, hc, rfl⟩ := hL
  have hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t := by
    intro i t ht
    have := hs i t ht 0 ⟨le_rfl, hd⟩
    rwa [coneArc_zero, chordPoint_zero] at this
  exact ⟨n, m, _, _, hΘ.isRelLinkParam hfix hp, isStraight_comp hdε hs hp hc,
    image_bandSet_union_arcSet Θ b a⟩

/-- A straight-ended link is carried to a coned link by the inverse of a straightening map. -/
theorem _root_.Skein.IsStraightLink.isConedLink_image {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ' : E3 → E3}
    (hΘ' : IsCylAut Θ') {d ε : ℝ} (hdε : d ≤ ε) (hd : 0 ≤ d)
    (hs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ' (chordPoint s (ξ i t)) = coneArc (ξ i t) s) {L : Set E3} (hL : IsStraightLink ξ ε L) :
    IsConedLink ξ d (Θ' '' L) := by
  obtain ⟨n, m, b, a, hp, hc, rfl⟩ := hL
  have hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ' (ξ i t) = ξ i t := by
    intro i t ht
    have := hs i t ht 0 ⟨le_rfl, hd⟩
    rwa [coneArc_zero, chordPoint_zero] at this
  exact ⟨n, m, _, _, hΘ'.isRelLinkParam hfix hp, isConed_comp hdε hs hp hc,
    image_bandSet_union_arcSet Θ' b a⟩

/-- An automorphism of the cylinder fixing the framed points carries isotopies of relative links
to isotopies. -/
theorem Directed.RelBandIsotopic.image_cylAut {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3}
    (hΘ : IsCylAut Θ) (hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t) {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (Θ '' L) (Θ '' L') := by
  obtain ⟨n, m, b, a, hfam, rfl, rfl⟩ := exists_isRelFamily_of_relIsotopic h
  have h1 := relIsotopic_of_isRelFamily (isRelFamily_cylAut (Θ := fun _ => Θ)
    (hΘ.contDiff.comp contDiff_snd) (fun _ _ => hΘ) (fun _ _ => hfix) hfam)
  rwa [← image_bandSet_union_arcSet, ← image_bandSet_union_arcSet] at h1

/-- **A smooth family of automorphisms moves a family of relative links through an isotopy**,
from the image of its first member under the first map to the image of its last member under the
last map. -/
theorem relBandIsotopic_of_family {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : ℝ → E3 → E3}
    (hs : ContDiff ℝ ∞ fun x : ℝ × E3 => Θ x.1 x.2) (hΘ : ∀ u, IsCylAut (Θ u))
    (hfix : ∀ u, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ u (ξ i t) = ξ i t) {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L') :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (Θ 0 '' L) (Θ 1 '' L') := by
  obtain ⟨n, m, b, a, hfam, rfl, rfl⟩ := exists_isRelFamily_of_relIsotopic h
  have h1 := relIsotopic_of_isRelFamily (isRelFamily_cylAut hs (fun u _ => hΘ u)
    (fun u _ => hfix u) hfam)
  rwa [← image_bandSet_union_arcSet, ← image_bandSet_union_arcSet] at h1

/-- An automorphism of the cylinder fixing the framed points carries relative links to relative
links. -/
theorem Directed.IsRelLink.image_cylAut {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3} (hΘ : IsCylAut Θ)
    (hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t) {L : Set E3}
    (h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (Θ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, _, _, hΘ.isRelLinkParam hfix hp, image_bandSet_union_arcSet Θ b a⟩

/-- An automorphism of the cylinder fixing the framed points carries isotopic relative links to
isotopic relative links. -/
theorem quot_mk_image_cylAut {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3} (hΘ : IsCylAut Θ)
    (hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t) {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L') :
    (Quot.mk _ ⟨Θ '' L.1, Directed.IsRelLink.image_cylAut hΘ hfix L.2⟩ :
      Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) =
      Quot.mk _ ⟨Θ '' L'.1, Directed.IsRelLink.image_cylAut hΘ hfix L'.2⟩ := by
  have hF : ∀ K K' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ K K' →
      (Quot.mk _ ⟨Θ '' K.1, Directed.IsRelLink.image_cylAut hΘ hfix K.2⟩ :
        Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) =
        Quot.mk _ ⟨Θ '' K'.1, Directed.IsRelLink.image_cylAut hΘ hfix K'.2⟩ := by
    intro K K' hKK'
    induction hKK' with
    | rel x y hxy =>
      exact Quot.sound (Relation.EqvGen.rel _ _ (Directed.RelBandIsotopic.image_cylAut hΘ hfix hxy))
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact congrArg (Quot.lift (fun K : Directed.RelLink 𝓘(ℝ, E3) cyl ξ =>
    (Quot.mk _ ⟨Θ '' K.1, Directed.IsRelLink.image_cylAut hΘ hfix K.2⟩ :
      Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ)) hF) h

/-! ## The relations under a straightening map -/

section Relations

variable {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {k : ℕ} {ξ : Fin k → ℝ → E3} {Θ : E3 → E3}
  {d ε : ℝ}

/-- A Kauffman quadruple of coned links is carried to a Kauffman quadruple of straight-ended
links. -/
theorem IsConedQuadruple.isStraightQuadruple_image (hΘ : IsCylAut Θ) (hdε : d ≤ ε) (hd : 0 ≤ d)
    (hs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ (coneArc (ξ i t) s) = chordPoint s (ξ i t)) {Lp Lm L0 Li : Set E3}
    (h : IsConedQuadruple o ξ ε Lp Lm L0 Li) :
    IsStraightQuadruple o ξ d (Θ '' Lp) (Θ '' Lm) (Θ '' L0) (Θ '' Li) := by
  obtain ⟨h0, hi, φ, hφ, hφc, ⟨n, m, b, a, hpar, hcone, hLp, hover, hunder⟩,
    ⟨n', m', b', a', hpar', hcone', hLm, hover', hunder'⟩, e1, e2, e3, e4, e5, e6, e7⟩ := h
  have hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t := by
    intro i t ht
    have := hs i t ht 0 ⟨le_rfl, hd⟩
    rwa [coneArc_zero, chordPoint_zero] at this
  have hinj := hΘ.bijective.1
  refine ⟨h0.isStraightLink_image hΘ hdε hd hs, hi.isStraightLink_image hΘ hdε hd hs, Θ ∘ φ,
    hΘ.isOrientedBall hφ, hΘ.image_standardBall_subset hφc,
    ⟨n, m, _, _, hΘ.isRelLinkParam hfix hpar, isStraight_comp hdε hs hpar hcone,
      by rw [hLp, image_bandSet_union_arcSet],
      hover.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ),
      hunder.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ)⟩,
    ⟨n', m', _, _, hΘ.isRelLinkParam hfix hpar', isStraight_comp hdε hs hpar' hcone',
      by rw [hLm, image_bandSet_union_arcSet],
      hover'.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ),
      hunder'.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter hinj, e1]
  · rw [image_comp, image_comp, ← image_inter hinj, e2]
  · rw [image_comp, image_comp, ← image_inter hinj, e3]
  · rw [image_comp, image_comp, ← image_inter hinj, e4]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e5]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e6]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e7]

/-- A twist of the framing between coned links is carried to a twist of the framing between
straight-ended links. -/
theorem IsConedTwist.isStraightTwist_image (hΘ : IsCylAut Θ) (hdε : d ≤ ε) (hd : 0 ≤ d)
    (hs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ (coneArc (ξ i t) s) = chordPoint s (ξ i t)) {L L' : Set E3} (h : IsConedTwist o ξ ε L L') :
    IsStraightTwist o ξ d (Θ '' L) (Θ '' L') := by
  obtain ⟨hL', φ, hφ, hφc, ⟨n, m, b, a, hpar, hcone, hL, hflat⟩, e1, e2, e3⟩ := h
  have hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t := by
    intro i t ht
    have := hs i t ht 0 ⟨le_rfl, hd⟩
    rwa [coneArc_zero, chordPoint_zero] at this
  have hinj := hΘ.bijective.1
  refine ⟨hL'.isStraightLink_image hΘ hdε hd hs, Θ ∘ φ, hΘ.isOrientedBall hφ,
    hΘ.image_standardBall_subset hφc,
    ⟨n, m, _, _, hΘ.isRelLinkParam hfix hpar, isStraight_comp hdε hs hpar hcone,
      by rw [hL, image_bandSet_union_arcSet],
      hflat.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ)⟩, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter hinj, e1]
  · rw [image_comp, image_comp, ← image_inter hinj, e2]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e3]

/-- The union of a coned link with a trivial component is carried to the union of a
straight-ended link with a trivial component. -/
theorem IsConedTrivialUnion.isStraightTrivialUnion_image (hΘ : IsCylAut Θ) (hdε : d ≤ ε)
    (hd : 0 ≤ d)
    (hs : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) d,
      Θ (coneArc (ξ i t) s) = chordPoint s (ξ i t)) {L L' : Set E3}
    (h : IsConedTrivialUnion o ξ ε L L') : IsStraightTrivialUnion o ξ d (Θ '' L) (Θ '' L') := by
  obtain ⟨hL, hL', φ, hφ, hφc, hdisj, e⟩ := h
  refine ⟨hL.isStraightLink_image hΘ hdε hd hs, hL'.isStraightLink_image hΘ hdε hd hs, Θ ∘ φ,
    hΘ.isOrientedBall hφ, hΘ.image_standardBall_subset hφc, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff hΘ.bijective.1).2 hdisj
  · rw [e, image_union, image_comp]

end Relations

/-! ## Straight-ended links and isotopy classes -/

section Main

variable {k : ℕ} (ξ : Fin k → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
  (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
  (hy : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 ≠ 0)
  (hz : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ξ i t 2 ∧ ξ i t 2 < 1)

include hξ hside hy hz

/-- **Every relative link is isotopic to a straight-ended one.**  From `exists_isConedLink` and
`exists_straightening`: the isotopy to a coned link is followed through the straightening
maps. -/
theorem exists_isStraightLink {L : Set E3} (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L) :
    ∃ (d : ℝ) (L' : Set E3), 0 < d ∧ IsStraightLink ξ d L' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L L' := by
  obtain ⟨ε, K, hε, hK, hiso⟩ := exists_isConedLink ξ hξ hside hL
  obtain ⟨d₀, hd₀, H⟩ := exists_straightening hξ hside hy hz
  have hd : 0 < min ε d₀ := lt_min hε hd₀
  obtain ⟨Θ, hs, hΘ, hfix, h0, h1⟩ := H (min ε d₀) ⟨hd, min_le_right _ _⟩
  refine ⟨min ε d₀, Θ 1 '' K, hd,
    hK.isStraightLink_image (hΘ 1) (min_le_left _ _) hd.le h1, ?_⟩
  have h2 := relBandIsotopic_of_family hs hΘ hfix hiso
  have e : Θ 0 '' L = L := by
    rw [show Θ 0 = id from funext h0, image_id]
  rwa [e] at h2

/-- **Straight-ended links in one isotopy class are joined through straight-ended links.**  If
two straight-ended relative links have the same class, they are joined by a chain of families of
relative links all straight to one positive depth.  The inverse of a straightening map makes the
two links coned; `exists_eqvGen_conedStep` joins these by families of coned links, which the
straightening map carries back. -/
theorem exists_eqvGen_straightStep {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hL : IsStraightLink ξ d₁ L.1) (hL' : IsStraightLink ξ d₂ L'.1)
    (h : (Quot.mk _ L : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) = Quot.mk _ L') :
    ∃ d : ℝ, 0 < d ∧ Relation.EqvGen (StraightStep ξ d) L.1 L'.1 := by
  obtain ⟨d₀, hd₀, H⟩ := exists_straightening hξ hside hy hz
  have hd : 0 < min (min d₁ d₂) d₀ := lt_min (lt_min hd₁ hd₂) hd₀
  obtain ⟨Θ, -, hΘ, hfix, -, h1⟩ := H _ ⟨hd, min_le_right _ _⟩
  obtain ⟨Θ', hΘ', hl, hr⟩ := (hΘ 1).exists_inverse
  have hfix' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ' (ξ i t) = ξ i t := by
    intro i t ht
    have := hl (ξ i t)
    rwa [hfix 1 i t ht] at this
  have h1' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (min (min d₁ d₂) d₀),
      Θ' (chordPoint s (ξ i t)) = coneArc (ξ i t) s := by
    intro i t ht s hs
    rw [← h1 i t ht s hs, hl]
  -- the two links made coned
  have hK : IsConedLink ξ (min (min d₁ d₂) d₀) (Θ' '' L.1) :=
    hL.isConedLink_image hΘ' ((min_le_left _ _).trans (min_le_left _ _)) hd.le h1'
  have hK' : IsConedLink ξ (min (min d₁ d₂) d₀) (Θ' '' L'.1) :=
    hL'.isConedLink_image hΘ' ((min_le_left _ _).trans (min_le_right _ _)) hd.le h1'
  obtain ⟨ε, hε, hchain⟩ := exists_eqvGen_conedStep ξ hξ hside hd hd
    (L := ⟨Θ' '' L.1, Directed.IsRelLink.image_cylAut hΘ' hfix' L.2⟩)
    (L' := ⟨Θ' '' L'.1, Directed.IsRelLink.image_cylAut hΘ' hfix' L'.2⟩)
    hK hK' (quot_mk_image_cylAut hΘ' hfix' h)
  -- the chain carried back
  have hε' : 0 < min ε (min (min d₁ d₂) d₀) := lt_min hε hd
  have hstep : ∀ X Y : Set E3, ConedStep ξ ε X Y →
      StraightStep ξ (min ε (min (min d₁ d₂) d₀)) (Θ 1 '' X) (Θ 1 '' Y) := by
    rintro X Y ⟨n, m, b, a, hfam, hcone, rfl, rfl⟩
    refine ⟨n, m, fun u i p => Θ 1 (b u i p), fun u j p => Θ 1 (a u j p),
      isRelFamily_cylAut (Θ := fun _ => Θ 1) ((hΘ 1).contDiff.comp contDiff_snd)
        (fun _ _ => hΘ 1) (fun _ _ => hfix 1) hfam, fun u hu => ?_,
      image_bandSet_union_arcSet _ _ _, image_bandSet_union_arcSet _ _ _⟩
    exact isStraight_comp (min_le_left _ _)
      (fun i t ht s hs => h1 i t ht s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) (hfam.2.2 u hu)
      (hcone u hu)
  have hgen : ∀ X Y : Set E3, Relation.EqvGen (ConedStep ξ ε) X Y →
      Relation.EqvGen (StraightStep ξ (min ε (min (min d₁ d₂) d₀))) (Θ 1 '' X) (Θ 1 '' Y) := by
    intro X Y hXY
    induction hXY with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ (hstep x y hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hback : ∀ X : Set E3, Θ 1 '' (Θ' '' X) = X := by
    intro X
    rw [image_image]
    simp only [hr, image_id']
  have := hgen _ _ hchain
  simp only [hback] at this
  exact ⟨_, hε', this⟩

/-- **Every Kauffman quadruple of relative links is, link by link, isotopic to one of
straight-ended links.**  From `exists_isConedQuadruple` and `exists_straightening`. -/
theorem exists_isStraightQuadruple (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    {Lp Lm L0 Li : Set E3} (h : Directed.IsRelKauffmanQuadruple o cyl ξ Lp Lm L0 Li) :
    ∃ (d : ℝ) (Lp' Lm' L0' Li' : Set E3), 0 < d ∧ IsStraightQuadruple o ξ d Lp' Lm' L0' Li' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lp Lp' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Lm Lm' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L0 L0' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ Li Li' := by
  obtain ⟨ε, Kp, Km, K0, Ki, hε, hK, ip, im, i0, ii⟩ := exists_isConedQuadruple o ξ hξ hside h
  obtain ⟨d₀, hd₀, H⟩ := exists_straightening hξ hside hy hz
  have hd : 0 < min ε d₀ := lt_min hε hd₀
  obtain ⟨Θ, hs, hΘ, hfix, h0, h1⟩ := H (min ε d₀) ⟨hd, min_le_right _ _⟩
  have e : ∀ X : Set E3, Θ 0 '' X = X := fun X => by
    rw [show Θ 0 = id from funext h0, image_id]
  have key : ∀ X Y : Set E3, Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X Y →
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X (Θ 1 '' Y) := fun X Y hXY => by
    have := relBandIsotopic_of_family hs hΘ hfix hXY
    rwa [e] at this
  exact ⟨min ε d₀, _, _, _, _, hd,
    hK.isStraightQuadruple_image (hΘ 1) (min_le_left _ _) hd.le h1, key _ _ ip, key _ _ im,
    key _ _ i0, key _ _ ii⟩

/-- **Every twist of the framing of a relative link is, link by link, isotopic to a twist between
straight-ended links.**  From `exists_isConedTwist` and `exists_straightening`. -/
theorem exists_isStraightTwist (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {L L' : Set E3}
    (h : Directed.IsRelFramingTwist o cyl ξ L L') :
    ∃ (d : ℝ) (K K' : Set E3), 0 < d ∧ IsStraightTwist o ξ d K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' := by
  obtain ⟨ε, K, K', hε, hK, i1, i2⟩ := exists_isConedTwist o ξ hξ hside h
  obtain ⟨d₀, hd₀, H⟩ := exists_straightening hξ hside hy hz
  have hd : 0 < min ε d₀ := lt_min hε hd₀
  obtain ⟨Θ, hs, hΘ, hfix, h0, h1⟩ := H (min ε d₀) ⟨hd, min_le_right _ _⟩
  have e : ∀ X : Set E3, Θ 0 '' X = X := fun X => by
    rw [show Θ 0 = id from funext h0, image_id]
  have key : ∀ X Y : Set E3, Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X Y →
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X (Θ 1 '' Y) := fun X Y hXY => by
    have := relBandIsotopic_of_family hs hΘ hfix hXY
    rwa [e] at this
  exact ⟨min ε d₀, _, _, hd, hK.isStraightTwist_image (hΘ 1) (min_le_left _ _) hd.le h1,
    key _ _ i1, key _ _ i2⟩

/-- **Every union of a relative link with a trivial component is, link by link, isotopic to such
a union of straight-ended links.**  From `exists_isConedTrivialUnion` and
`exists_straightening`. -/
theorem exists_isStraightTrivialUnion (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {L L' : Set E3}
    (h : Directed.IsRelTrivialUnion o cyl ξ L L') :
    ∃ (d : ℝ) (K K' : Set E3), 0 < d ∧ IsStraightTrivialUnion o ξ d K K' ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L K ∧
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L' K' := by
  obtain ⟨ε, K, K', hε, hK, i1, i2⟩ := exists_isConedTrivialUnion o ξ hξ hside h
  obtain ⟨d₀, hd₀, H⟩ := exists_straightening hξ hside hy hz
  have hd : 0 < min ε d₀ := lt_min hε hd₀
  obtain ⟨Θ, hs, hΘ, hfix, h0, h1⟩ := H (min ε d₀) ⟨hd, min_le_right _ _⟩
  have e : ∀ X : Set E3, Θ 0 '' X = X := fun X => by
    rw [show Θ 0 = id from funext h0, image_id]
  have key : ∀ X Y : Set E3, Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X Y →
      Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ X (Θ 1 '' Y) := fun X Y hXY => by
    have := relBandIsotopic_of_family hs hΘ hfix hXY
    rwa [e] at this
  exact ⟨min ε d₀, _, _, hd, hK.isStraightTrivialUnion_image (hΘ 1) (min_le_left _ _) hd.le h1,
    key _ _ i1, key _ _ i2⟩

end Main

end RelKauffmanCylinder

end Skein
