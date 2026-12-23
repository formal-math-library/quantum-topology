/-
Images of framed tangles under a map of space together with a rule that carries the framing
vectors.
-/
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Images of framed tangles under maps with a rule for the framing

`TangleB.IsCarriedBy` of `Canon.Lemmas.Tangle.MapImage` says that a map `Φ` of space carries a
tangle to a tangle.  Here a framed tangle is carried by a pair: the map `Φ`, applied to the
points, and a smooth map `F` from pairs of a point and a vector to vectors, applied to the pairs
of a point of the tangle and the framing vector there.  The rule `F` may be the differential of
`Φ`, or it may keep the framing vectors, or change them where `Φ` is the identity; all that is
asked is that the new framing vectors are not tangent to the image and that the vector
`(0, -1, 0)` at the end points is kept.

## Main definitions and results

* `FramedTangleB.IsCarriedBy T Φ F`: the pair `(Φ, F)` carries the framed tangle `T`.
* `FramedTangleB.IsCarriedBy.image`: the image of `T`.
* `FramedTangleB.fixedEndIsotopic_image`: a jointly smooth family of pairs that carry `T` and
  begins with the identity is a fixed-end isotopy from `T` to its image under the last pair.
* `FramedTangleB.IsProduct.isCarriedBy`, `FramedTangleB.IsProduct.image`: a pair that carries the
  lower factor of a product and whose conjugate by the shift carries the upper factor carries
  the product, and the images form a product.
* `FramedTangleB.IsProduct.exists_fixedEndIsotopic_image`: the same for a family.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- The framing vector at a point of a framed tangle is not a multiple of a direction of the
tangle at that point. -/
theorem ne_smul_of_mem_framing (T : FramedTangleB a c) {p ν v : ℝ × ℝ × ℝ}
    (hν : (p, ν) ∈ T.framing) (hv : (p, v) ∈ T.toTangleB.orientedCarrier) (r : ℝ) : ν ≠ r • v := by
  rcases hν with ⟨i, t, ht, e⟩ | ⟨j, t, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have h1 : (T.arc i t, deriv (T.arc i) t) ∈ T.toTangleB.orientedCarrier := by
      simpa using T.toTangleB.mem_orientedCarrier_arc i ht one_pos
    obtain ⟨k, -, rfl⟩ := T.toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier h1 hv
    rw [smul_smul]
    exact T.arcFrame_not_tangent i t ht _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have h1 : (T.circle j t, deriv (T.circle j) t) ∈ T.toTangleB.orientedCarrier := by
      simpa using T.toTangleB.mem_orientedCarrier_circle j t one_pos
    obtain ⟨k, -, rfl⟩ := T.toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier h1 hv
    rw [smul_smul]
    exact T.circleFrame_not_tangent j t _

/-- A point of a framed tangle on the plane of the bottom or of the top face of its box carries
the framing vector `(0, -1, 0)`. -/
theorem mem_framing_of_mem_orientedCarrier_of_face (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.toTangleB.orientedCarrier)
    (hz : q.1.2.2 ≤ 0 ∨ T.height ≤ q.1.2.2) : (q.1, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ T.framing := by
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
  · have h1 := T.mem_framing_arc i ht
    rwa [T.arcFrame_eq_of_face i ht hz] at h1
  · obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz (not_le.2 h5)
    · exact absurd hz (not_le.2 h6)

/-- `T.IsCarriedBy Φ F`: the map `Φ` of space and the rule `F` for the framing vectors carry the
framed tangle `T` to a framed tangle in the same box with the same end points.  The map `Φ`
carries the underlying tangle, the rule `F` is a smooth map from pairs of a point and a vector to
vectors, the vector that `F` gives for a point of `T` and the framing vector there is not a
multiple of the image, under the differential of `Φ`, of a direction of `T` at that point, and
`F` gives `(0, -1, 0)` for the end points of the arcs and the vector `(0, -1, 0)`. -/
structure IsCarriedBy (T : FramedTangleB a c) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) : Prop where
  toTangleB : T.toTangleB.IsCarriedBy Φ
  contDiff : ContDiff ℝ ∞ F
  not_tangent : ∀ p ν v, (p, ν) ∈ T.framing → (p, v) ∈ T.toTangleB.orientedCarrier →
    ∀ r : ℝ, F (p, ν) ≠ r • fderiv ℝ Φ p v
  arc_zero : ∀ i, F (T.arc i 0, (0, -1, 0)) = (0, -1, 0)
  arc_one : ∀ i, F (T.arc i 1, (0, -1, 0)) = (0, -1, 0)

namespace IsCarriedBy

variable {T : FramedTangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}

/-- The image of a framed tangle under a pair that carries it: the components are composed with
the map of space, and the framing vectors are given by the rule. -/
def image (h : T.IsCarriedBy Φ F) : FramedTangleB a c where
  toTangleB := h.toTangleB.image
  arcFrame i t := F (T.arc i t, T.arcFrame i t)
  circleFrame j t := F (T.circle j t, T.circleFrame j t)
  arcFrame_not_tangent i t ht r := by
    rw [TangleB.IsCarriedBy.deriv_image_arc]
    exact h.not_tangent _ _ _ (T.mem_framing_arc i ht)
      (by simpa using T.toTangleB.mem_orientedCarrier_arc i ht one_pos) r
  arcFrame_zero i := by
    rw [T.arcFrame_zero]
    exact h.arc_zero i
  arcFrame_one i := by
    rw [T.arcFrame_one]
    exact h.arc_one i
  arcFrame_contDiff i := h.contDiff.comp ((T.arc_contDiff i).prodMk (T.arcFrame_contDiff i))
  circleFrame_not_tangent j t r := by
    rw [TangleB.IsCarriedBy.deriv_image_circle]
    exact h.not_tangent _ _ _ (T.mem_framing_circle j t)
      (by simpa using T.toTangleB.mem_orientedCarrier_circle j t one_pos) r
  circleFrame_periodic j t := by
    show F (T.circle j (t + 1), T.circleFrame j (t + 1)) = F (T.circle j t, T.circleFrame j t)
    rw [T.circle_periodic j t, T.circleFrame_periodic j t]
  circleFrame_contDiff j :=
    h.contDiff.comp ((T.circle_contDiff j).prodMk (T.circleFrame_contDiff j))

@[simp] theorem image_toTangle (h : T.IsCarriedBy Φ F) : h.image.toTangleB = h.toTangleB.image :=
  rfl

@[simp] theorem image_arcFrame (h : T.IsCarriedBy Φ F) (i : Fin a) (t : ℝ) :
    h.image.arcFrame i t = F (T.arc i t, T.arcFrame i t) := rfl

@[simp] theorem image_circleFrame (h : T.IsCarriedBy Φ F) (j : Fin c) (t : ℝ) :
    h.image.circleFrame j t = F (T.circle j t, T.circleFrame j t) := rfl

/-- The framing of the image of a framed tangle is the image of its framing under the map of
space and the rule for the framing vectors. -/
theorem framing_image (h : T.IsCarriedBy Φ F) :
    h.image.framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (Φ q.1, F q)) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_framing_arc i ht, rfl⟩
    · exact ⟨_, T.mem_framing_circle j t, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- The rule of a pair that carries a framed tangle keeps the vector `(0, -1, 0)` at the points
of the tangle on the planes of the bottom and of the top face. -/
theorem apply_of_face (h : T.IsCarriedBy Φ F) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ T.framing) (hz : q.1.2.2 ≤ 0 ∨ T.height ≤ q.1.2.2) :
    F (q.1, (0, -1, 0)) = (0, -1, 0) := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact h.arc_zero i
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]
      exact h.arc_one i
    obtain ⟨-, -, -, -, p5, p6⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
    rcases hz with hz | hz
    · exact absurd hz (not_le.2 p5)
    · exact absurd hz (not_le.2 p6)
  · obtain ⟨-, -, -, -, p5, p6⟩ := T.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz (not_le.2 p5)
    · exact absurd hz (not_le.2 p6)

end IsCarriedBy

/-- **A family of pairs that carry a framed tangle is a fixed-end isotopy.**  Let `H u` be a
jointly smooth family of maps of `ℝ³` and `G u` a jointly smooth family of rules for the framing
vectors such that `H 0` is the identity on `T`, `G 0` gives back the framing vectors of `T`, and
the pair `(H u, G u)` carries `T` for all `u ∈ [0, 1]`.  Then `T` is fixed-end isotopic to its
image under `(H 1, G 1)`. -/
theorem fixedEndIsotopic_image (T : FramedTangleB a c) {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2))
    (hG : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2))
    (h0 : ∀ p ∈ T.toTangleB.carrier, H 0 p = p) (hG0 : ∀ q ∈ T.framing, G 0 q = q.2)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) (G u)) :
    T.FixedEndIsotopic (hc 1 ⟨zero_le_one, le_rfl⟩).image := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨K, hK⟩ : ∃ K : ℝ → FramedTangleB a c, K = fun s => (hc _ (hσ s)).image := ⟨_, rfl⟩
  have hKw : ∀ s, (K s).width = T.width := fun s => by rw [hK]; rfl
  have hKh : ∀ s, (K s).height = T.height := fun s => by rw [hK]; rfl
  have hKarc : ∀ s i t, (K s).arc i t = H (Real.smoothTransition s) (T.arc i t) :=
    fun s i t => by rw [hK]; rfl
  have hKcirc : ∀ s j t, (K s).circle j t = H (Real.smoothTransition s) (T.circle j t) :=
    fun s j t => by rw [hK]; rfl
  have hKA : ∀ s i t, (K s).arcFrame i t =
      G (Real.smoothTransition s) (T.arc i t, T.arcFrame i t) := fun s i t => by rw [hK]; rfl
  have hKC : ∀ s j t, (K s).circleFrame j t =
      G (Real.smoothTransition s) (T.circle j t, T.circleFrame j t) :=
    fun s j t => by rw [hK]; rfl
  refine ⟨K, ⟨TangleB.IsSmoothFamily.of_forall (fun s => (hKw s).trans (hKw 0).symm)
    (fun s => (hKh s).trans (hKh 0).symm) (fun i => ?_) (fun j => ?_), fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => ((K p.1).toTangleB).arc i p.2) =
        fun p : ℝ × ℝ => H (Real.smoothTransition p.1) (T.arc i p.2) :=
      funext fun p => hKarc _ _ _
    rw [e]
    exact hH.comp ((hσs.comp contDiff_fst).prodMk ((T.arc_contDiff i).comp contDiff_snd))
  · have e : (fun p : ℝ × ℝ => ((K p.1).toTangleB).circle j p.2) =
        fun p : ℝ × ℝ => H (Real.smoothTransition p.1) (T.circle j p.2) :=
      funext fun p => hKcirc _ _ _
    rw [e]
    exact hH.comp ((hσs.comp contDiff_fst).prodMk ((T.circle_contDiff j).comp contDiff_snd))
  · have e : (fun p : ℝ × ℝ => (K p.1).arcFrame i p.2) =
        fun p : ℝ × ℝ => G (Real.smoothTransition p.1) (T.arc i p.2, T.arcFrame i p.2) :=
      funext fun p => hKA _ _ _
    rw [e]
    exact hG.comp ((hσs.comp contDiff_fst).prodMk
      (((T.arc_contDiff i).comp contDiff_snd).prodMk ((T.arcFrame_contDiff i).comp contDiff_snd)))
  · have e : (fun p : ℝ × ℝ => (K p.1).circleFrame j p.2) =
        fun p : ℝ × ℝ => G (Real.smoothTransition p.1) (T.circle j p.2, T.circleFrame j p.2) :=
      funext fun p => hKC _ _ _
    rw [e]
    exact hG.comp ((hσs.comp contDiff_fst).prodMk
      (((T.circle_contDiff j).comp contDiff_snd).prodMk
        ((T.circleFrame_contDiff j).comp contDiff_snd)))
  · show (K s).arc i 0 = (K 0).arc i 0
    rw [hKarc, hKarc, (hc _ (hσ s)).toTangleB.arc_zero, (hc _ (hσ 0)).toTangleB.arc_zero]
  · show (K s).arc i 1 = (K 0).arc i 1
    rw [hKarc, hKarc, (hc _ (hσ s)).toTangleB.arc_one, (hc _ (hσ 0)).toTangleB.arc_one]
  · refine isReparam_of_eqOn (hKw 0).symm (hKh 0).symm (fun i t ht => ?_) (fun j t => ?_)
      (fun i t ht => ?_) (fun j t => ?_)
    · rw [hKarc, Real.smoothTransition.zero, h0 _ (T.toTangleB.arc_mem_carrier i ht)]
    · rw [hKcirc, Real.smoothTransition.zero, h0 _ (T.toTangleB.circle_mem_carrier j t)]
    · rw [hKA, Real.smoothTransition.zero, hG0 _ (T.mem_framing_arc i ht)]
    · rw [hKC, Real.smoothTransition.zero, hG0 _ (T.mem_framing_circle j t)]
  · refine isReparam_of_eqOn (hKw 1) (hKh 1) (fun i t ht => ?_) (fun j t => ?_)
      (fun i t ht => ?_) (fun j t => ?_)
    · rw [hKarc, Real.smoothTransition.one]
      rfl
    · rw [hKcirc, Real.smoothTransition.one]
      rfl
    · rw [hKA, Real.smoothTransition.one]
      rfl
    · rw [hKC, Real.smoothTransition.one]
      rfl

/-! ### Products -/

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {S₁ : FramedTangleB a₁ c₁} {S₂ : FramedTangleB a₂ c₂}
  {T : FramedTangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}

/-- **A pair that carries the factors of a product of framed tangles carries the product.**  If
`(Φ, F)` carries the lower factor and the conjugate of `(Φ, F)` by the translation by the height
of the lower factor carries the upper factor, then `(Φ, F)` carries every product of the two. -/
theorem IsProduct.isCarriedBy (h : S₁.IsProduct S₂ T) (h₂ : S₂.IsCarriedBy Φ F)
    (h₁ : S₁.IsCarriedBy (fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
      fun q => F (q.1 + (0, 0, S₂.height), q.2)) : T.IsCarriedBy Φ F := by
  obtain ⟨hT, hfr⟩ := h
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  have hh : T.height = S₁.height + S₂.height := hT.height_eq
  have hmem : ∀ p ν, (p, ν) ∈ T.framing ↔
      (p, ν) ∈ S₂.framing ∨ (p - (0, 0, S₂.height), ν) ∈ S₁.framing := fun p ν => by
    rw [hfr, mem_union, TangleB.mem_image_add_iff]
  -- a point of both factors lies on the level where they meet
  have hlev : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) S₂.height →
      (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 ∈ Icc (0 : ℝ) S₁.height → p.2.2 = S₂.height := by
    intro p h2 h1
    have e : (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 = p.2.2 - S₂.height := rfl
    rw [e] at h1
    linarith [h2.2, h1.1]
  have hconj : ∀ p v, fderiv ℝ (fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
      (p - (0, 0, S₂.height)) v = fderiv ℝ Φ p v := fun p v => by
    rw [TangleB.fderiv_conj_add, sub_add_cancel]
  -- the rule keeps `(0, -1, 0)` at the points of the product on the two faces of its box
  have hend : ∀ p : ℝ × ℝ × ℝ, (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ T.framing →
      p.2.2 = 0 ∨ p.2.2 = T.height → F (p, (0, -1, 0)) = (0, -1, 0) := by
    intro p hν hz
    rcases (hmem p _).1 hν with hν | hν
    · have h2 := S₂.snd_snd_mem_Icc_of_mem_framing hν
      refine h₂.apply_of_face hν (Or.inl ?_)
      rcases hz with hz | hz
      · exact hz.le
      · exact absurd h2.2 (not_le.2 (by show S₂.height < p.2.2; rw [hz, hh]; linarith))
    · have h1 := S₁.snd_snd_mem_Icc_of_mem_framing hν
      have e : (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 = p.2.2 - S₂.height := rfl
      have h3 := h₁.apply_of_face hν (Or.inr ?_)
      · simpa only [sub_add_cancel] using h3
      · show S₁.height ≤ (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2
        rw [e]
        rcases hz with hz | hz
        · rw [e, hz] at h1
          linarith [h1.1]
        · rw [hz, hh]
          linarith
  refine ⟨hT.isCarriedBy h₂.toTangleB h₁.toTangleB, h₂.contDiff, fun p ν v hν hv r => ?_,
    fun i => ?_, fun i => ?_⟩
  · rcases (hmem p ν).1 hν with hν | hν <;> rcases hT.mem_orientedCarrier_iff.1 hv with hv | hv
    · exact h₂.not_tangent p ν v hν hv r
    · -- the framing vector comes from the lower factor, the direction from the upper one
      have hz : p.2.2 = S₂.height := hlev p (S₂.snd_snd_mem_Icc_of_mem_framing hν)
        (S₁.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv)
      have hν0 : ν = (0, -1, 0) := S₂.eq_of_mem_framing_of_face hν (Or.inr hz.ge)
      have hz' : (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 ≤ 0 := by
        show p.2.2 - S₂.height ≤ 0
        rw [hz, sub_self]
      have h3 := h₁.not_tangent _ _ v
        (S₁.mem_framing_of_mem_orientedCarrier_of_face hv (Or.inl hz')) hv r
      rw [hconj] at h3
      simp only [sub_add_cancel] at h3
      rw [hν0]
      exact h3
    · -- the framing vector comes from the upper factor, the direction from the lower one
      have hz : p.2.2 = S₂.height := hlev p (S₂.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv)
        (S₁.snd_snd_mem_Icc_of_mem_framing hν)
      have hz' : (p - ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 ≤ 0 := by
        show p.2.2 - S₂.height ≤ 0
        rw [hz, sub_self]
      have hν0 : ν = (0, -1, 0) := S₁.eq_of_mem_framing_of_face hν (Or.inl hz')
      rw [hν0]
      exact h₂.not_tangent _ _ v
        (S₂.mem_framing_of_mem_orientedCarrier_of_face hv (Or.inr hz.ge)) hv r
    · have h3 := h₁.not_tangent _ ν v hν hv r
      rw [hconj] at h3
      simp only [sub_add_cancel] at h3
      exact h3
  · exact hend _ (by simpa [T.arcFrame_zero] using T.mem_framing_arc i (left_mem_Icc.2 zero_le_one))
      (T.arc_zero_mem i).2.2.2
  · exact hend _ (by simpa [T.arcFrame_one] using T.mem_framing_arc i (right_mem_Icc.2 zero_le_one))
      (T.arc_one_mem i).2.2.2

/-- **The images of the factors of a product of framed tangles form a product.**  If `(Φ, F)`
carries the lower factor and the product, and its conjugate by the translation by the height of
the lower factor carries the upper factor, then the image of the product is a product of the
images of the factors. -/
theorem IsProduct.image (h : S₁.IsProduct S₂ T) (h₂ : S₂.IsCarriedBy Φ F)
    (h₁ : S₁.IsCarriedBy (fun p => Φ (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
      fun q => F (q.1 + (0, 0, S₂.height), q.2)) (hT : T.IsCarriedBy Φ F) :
    h₁.image.IsProduct h₂.image hT.image := by
  refine ⟨h.1.image h₂.toTangleB h₁.toTangleB hT.toTangleB, ?_⟩
  rw [hT.framing_image, h₁.framing_image, h₂.framing_image, h.2, image_union, image_image,
    image_image]
  congr 1
  refine image_congr fun q _ => ?_
  refine Prod.ext ?_ rfl
  show Φ (q.1 + (0, 0, S₂.height)) = Φ (q.1 + (0, 0, S₂.height)) - (0, 0, S₂.height) +
    (0, 0, S₂.height)
  rw [sub_add_cancel]

/-- **A family of pairs that carry the factors of a product of framed tangles.**  Let `H u` be
a jointly smooth family of maps of `ℝ³` and `G u` a jointly smooth family of rules for the
framing vectors, with `H 0` the identity and `G 0` the rule that keeps the vectors, such that
for `u ∈ [0, 1]` the pair `(H u, G u)` carries the lower factor and its conjugate by the
translation by the height of the lower factor carries the upper factor.  Then the product is
fixed-end isotopic to a product of the images of the factors under the last pair, which are
fixed-end isotopic to the factors. -/
theorem IsProduct.exists_fixedEndIsotopic_image (h : S₁.IsProduct S₂ T)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2))
    (hG : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2))
    (h0 : ∀ p, H 0 p = p) (hG0 : ∀ q, G 0 q = q.2)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u) (G u))
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy (fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
        fun q => G u (q.1 + (0, 0, S₂.height), q.2)) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧
      S₁.FixedEndIsotopic (h₁ 1 ⟨zero_le_one, le_rfl⟩).image ∧
      S₂.FixedEndIsotopic (h₂ 1 ⟨zero_le_one, le_rfl⟩).image ∧
      (h₁ 1 ⟨zero_le_one, le_rfl⟩).image.IsProduct (h₂ 1 ⟨zero_le_one, le_rfl⟩).image T' := by
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) (G u) := fun u hu =>
    h.isCarriedBy (h₂ u hu) (h₁ u hu)
  have hH₁ : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) =>
      H p.1 (p.2 + (0, 0, S₂.height)) - (0, 0, S₂.height)) :=
    (hH.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub contDiff_const
  have hG₁ : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
      G p.1 (p.2.1 + (0, 0, S₂.height), p.2.2)) :=
    hG.comp (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add contDiff_const).prodMk
      (contDiff_snd.comp contDiff_snd)))
  exact ⟨(hT 1 ⟨zero_le_one, le_rfl⟩).image,
    fixedEndIsotopic_image T hH hG (fun p _ => h0 p) (fun q _ => hG0 q) hT,
    fixedEndIsotopic_image S₁ hH₁ hG₁ (fun p _ => by simp only [h0, add_sub_cancel_right])
      (fun q _ => by simp only [hG0]) h₁,
    fixedEndIsotopic_image S₂ hH hG (fun p _ => h0 p) (fun q _ => hG0 q) h₂,
    h.image (h₂ 1 ⟨zero_le_one, le_rfl⟩) (h₁ 1 ⟨zero_le_one, le_rfl⟩)
      (hT 1 ⟨zero_le_one, le_rfl⟩)⟩

end Product

end FramedTangleB
