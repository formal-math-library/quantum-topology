/-
An exchange of states at the boundary is isotopic, member by member, to an exchange of states
off the wall whose members are transverse to the wall: the statement from its three inputs,
which enter as hypotheses.
-/
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.TransverseParam

/-!
# Exchanges of states off the wall, transverse

Let `W` be a wall curve of the surface `S`.  The relation of the stated skein module which
exchanges the states of two consecutive ends has a picture in a half-ball at the boundary
(`Skein.StatedTangle.IsStateExchange`).  For the wall presentation of the skein module the
picture is needed off the wall, with all three members transverse to the wall.

* `Skein.KRel.image_diff_inter_eq`, `Skein.KRel.image_diff_diff_eq`: the image of a set without
  `R` under an injective map which fixes the points of `B`, for `R` disjoint from `B`, is the
  set inside `B` and the image of the rest outside `B`.
* `Skein.StatedTangle.exists_isStateExchangeOff_of`: **exchanges of states off the wall**, from its
  three inputs: the half-ball of an exchange of states is moved off the wall; the
  members of an exchange of states off the wall have parametrisations which run along each
  other outside the half-ball; parametrisations which run along each other off a
  closed set of the thickened surface are put in vertical position at the wall together, by
  one injective map of the thickened surface which fixes the points over the shadow of the
  closed set.

The three inputs are hypotheses of the statement.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

namespace KRel

variable {α : Type*} {Φ : α → α} {A B R : Set α}

/-- Inside a set `B` of fixed points of an injective map `Φ`, the image under `Φ` of a set `A`
without a set `R` disjoint from `B` is `A`. -/
theorem image_diff_inter_eq (hΦ : Injective Φ) (hfix : ∀ x ∈ B, Φ x = x) (hR : Disjoint R B) :
    Φ '' (A \ R) ∩ B = A ∩ B := by
  ext p
  constructor
  · rintro ⟨⟨x, ⟨hxA, -⟩, rfl⟩, hpB⟩
    have hx : Φ x = x := hΦ (hfix (Φ x) hpB)
    rw [hx] at hpB ⊢
    exact ⟨hxA, hpB⟩
  · rintro ⟨hpA, hpB⟩
    exact ⟨⟨p, ⟨hpA, fun hpR => hR.le_bot ⟨hpR, hpB⟩⟩, hfix p hpB⟩, hpB⟩

/-- Outside a set `B` of fixed points of an injective map `Φ`, the image under `Φ` of a set `A`
without a set `R` is the image of the part of `A` outside `B`, without `R`. -/
theorem image_diff_diff_eq (hΦ : Injective Φ) (hfix : ∀ x ∈ B, Φ x = x) :
    Φ '' (A \ R) \ B = Φ '' ((A \ B) \ R) := by
  ext p
  constructor
  · rintro ⟨⟨x, ⟨hxA, hxR⟩, rfl⟩, hpB⟩
    exact ⟨x, ⟨⟨hxA, fun hxB => hpB (by rwa [hfix x hxB])⟩, hxR⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hxA, hxB⟩, hxR⟩, rfl⟩
    refine ⟨⟨x, ⟨hxA, hxR⟩, rfl⟩, fun hpB => hxB ?_⟩
    have hx : Φ x = x := hΦ (hfix (Φ x) hpB)
    rwa [hx] at hpB

end KRel

namespace StatedTangle

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Exchanges of states at the boundary, off the wall, from three inputs.**  Let `o` be an
orientation of the surface `S` and `W` a subset of `S`.  Suppose that isotopy of stated tangles
is an equivalence relation; that an exchange of states is isotopic, member by member, to
one off the wall over `W`; that an exchange of states off the wall is isotopic, member
by member, to one whose first two members have one parametrisation and whose first and third
members have parametrisations which run along each other at all parameters whose core point is
outside the half-ball, the transversals through the points of the half-ball lying in the
half-ball; and that two parametrisations which run along each other off a closed set
`B` of the thickened surface, which lies over a closed set `Q` disjoint from `W` and contains
the transversals through its points, are put in vertical position at the wall by an injective
map of the thickened surface which fixes the points over `Q` and over the boundary, away from
`B`.  Then an exchange of states is isotopic, member by member, to an exchange of
states off the wall whose three members are transverse to the wall. -/
theorem exists_isStateExchangeOff_of [T2Space S] (o : Manifold.Orientation I S) {W : Set S}
    (μ ν : ℤˣ) (heqv : Equivalence (IsotopicB (I := I) (X := I.boundary S) (L := ℤˣ)))
    (hoff : ∀ {T₁ T₂ T₃ : StatedSurfaceTangle I S}, IsStateExchange o μ ν T₁ T₂ T₃ →
      ∃ T₁' T₂' T₃' : StatedSurfaceTangle I S, IsStateExchangeOff o W μ ν T₁' T₂' T₃' ∧
        T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃')
    (hsur : ∀ {T₁ T₂ T₃ : StatedSurfaceTangle I S}, IsStateExchangeOff o W μ ν T₁ T₂ T₃ →
      ∃ (T₁' T₂' T₃' : StatedSurfaceTangle I S) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
        (n m : Fin 2 → ℕ) (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
        (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ) (σ₁ σ₂ : Fin (m 0) → Bool → ℤˣ)
        (σ₃ : Fin (m 1) → Bool → ℤˣ) (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
        T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
        T₁' = StatedTangle.ofParam (hc 0) σ₁ ∧ T₂' = StatedTangle.ofParam (hc 0) σ₂ ∧
        T₃' = StatedTangle.ofParam (hc 1) σ₃ ∧
        IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
        Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' W) ∧
        T₁'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
          Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
        T₃'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
          Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
        T₁'.1.1 \ Prod.map ψ f '' standardHalfBall =
          T₃'.1.1 \ Prod.map ψ f '' standardHalfBall ∧
        NoEndBetween I T₃'.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
        T₁'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
        T₂'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ ∧
        (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) ∈ Prod.map ψ f '' standardHalfBall →
          ∀ t' ∈ Icc (-1 : ℝ) 1,
            Sum.elim (c k) (a k) x (s, t') ∈ Prod.map ψ f '' standardHalfBall) ∧
        ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
          core (c k) (a k) x s ∉ Prod.map ψ f '' standardHalfBall →
          (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s)
    (hpipe : ∀ {n m : Fin 2 → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ}
        {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
        (hp : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)) {Q : Set S}, IsClosed Q →
        Disjoint Q W → ∀ {B : Set (S × ℝ)}, IsClosed B → B ⊆ Prod.fst ⁻¹' Q →
        (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) ∈ B →
          ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ B) →
        (∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ B →
          (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) →
        ∃ (Φ : S × ℝ → S × ℝ) (R : Set (S × ℝ)) (c' : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
          (a' : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ),
          Injective Φ ∧ (∀ x : S × ℝ, x.1 ∈ Q ∪ I.boundary S → Φ x = x) ∧ Disjoint R B ∧
          ∀ k, ∃ h' : IsTangleParam I (I.boundary S) (c' k) (a' k),
            IsWallVertical I W (c' k) (a' k) ∧
            (∀ σ : Fin (m k) → Bool → ℤˣ,
              (StatedTangle.ofParam (hp k) σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
            (∀ σ : Fin (m k) → Bool → ℤˣ, bandEnds (a' k) σ = bandEnds (a k) σ) ∧
            bandSystemSet (c' k) (a' k) = Φ '' (bandSystemSet (c k) (a k) \ R) ∧
            (∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1, c k i (s, t) ∈ B → c' k i (s, t) = c k i (s, t)) ∧
            ∀ j, ∀ p ∈ bandRect, a k j p ∈ B → a' k j p = a k j p)
    {T₁ T₂ T₃ : StatedSurfaceTangle I S} (h : IsStateExchange o μ ν T₁ T₂ T₃) :
    ∃ T₁' T₂' T₃' : StatedSurfaceTangle I S, IsStateExchangeOff o W μ ν T₁' T₂' T₃' ∧
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
      T₁'.IsWallTransverse W ∧ T₂'.IsWallTransverse W ∧ T₃'.IsWallTransverse W := by
  -- the half-ball off the wall
  obtain ⟨U₁, U₂, U₃, hU, e₁, e₂, e₃⟩ := hoff h
  -- parametrisations which run along each other outside the half-ball
  obtain ⟨V₁, V₂, V₃, ψ, f, n, m, c, a, σ₁, σ₂, σ₃, hc, i₁, i₂, i₃, rfl, rfl, rfl, hψ, hf,
    hdisj, hin₁, hin₃, hout, hno, hst₁, hst₂, htr, hrun⟩ := hsur hU
  -- the shadow of the half-ball is closed and off the wall
  have hQ : IsClosed (ψ '' standardHalfDisc) :=
    (TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous).isClosed
  have hBQ : Prod.map ψ f '' standardHalfBall ⊆ Prod.fst ⁻¹' (ψ '' standardHalfDisc) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, hp.1, rfl⟩
  have hQW : Disjoint (ψ '' standardHalfDisc) W := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxW
    exact hdisj.le_bot ⟨⟨(x, 0), ⟨hx, by norm_num⟩, rfl⟩, hxW⟩
  have hBc : IsClosed (Prod.map ψ f '' standardHalfBall) :=
    ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (hψ.1.continuous.prodMap hf.1.continuous)).isClosed
  -- vertical position at the wall, away from the half-ball
  obtain ⟨Φ, R, c', a', hΦ, hfix, hR, hall⟩ := hpipe hc hQ hQW hBc hBQ htr hrun
  obtain ⟨h₀, hv₀, hiso₀, hends₀, hset₀, -, -⟩ := hall 0
  obtain ⟨h₁, hv₁, hiso₁, hends₁, hset₁, -, -⟩ := hall 1
  have hfixB : ∀ x ∈ Prod.map ψ f '' standardHalfBall, Φ x = x := fun x hx =>
    hfix x (Or.inl (hBQ hx))
  simp only [StatedTangle.ofParam_val] at hin₁ hin₃ hout hno hst₁ hst₂
  refine ⟨StatedTangle.ofParam h₀ σ₁, StatedTangle.ofParam h₀ σ₂, StatedTangle.ofParam h₁ σ₃,
    ⟨ψ, f, hψ, hf, hdisj, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩,
    heqv.trans (heqv.trans e₁ i₁) (hiso₀ σ₁), heqv.trans (heqv.trans e₂ i₂) (hiso₀ σ₂),
    heqv.trans (heqv.trans e₃ i₃) (hiso₁ σ₃), hv₀.isWallTransverse h₀ σ₁,
    hv₀.isWallTransverse h₀ σ₂, hv₁.isWallTransverse h₁ σ₃⟩
  · rw [StatedTangle.ofParam_val]
    change bandSystemSet (c' 0) (a' 0) ∩ _ = _
    rw [hset₀, image_diff_inter_eq hΦ hfixB hR, hin₁]
  · rw [StatedTangle.ofParam_val]
    change bandSystemSet (c' 1) (a' 1) ∩ _ = _
    rw [hset₁, image_diff_inter_eq hΦ hfixB hR, hin₃]
  · rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val]
    change bandSystemSet (c' 0) (a' 0) \ _ = bandSystemSet (c' 1) (a' 1) \ _
    rw [hset₀, hset₁, image_diff_diff_eq hΦ hfixB, image_diff_diff_eq hΦ hfixB, hout]
  · rw [StatedTangle.ofParam_val]
    change NoEndBetween I (bandSystemSet (c' 1) (a' 1)) _ _ _
    rw [hset₁]
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ hb
    have hx' : Φ x = x := hΦ (hfix (Φ x) (Or.inr hb))
    rw [hx'] at hb ⊢
    exact hno x hx hb
  · rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val]
    change bandEnds (a' 0) σ₁ = addEnds (bandEnds (a' 1) σ₃) _ _ μ ν
    rw [hends₀ σ₁, hends₁ σ₃]
    exact hst₁
  · rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val]
    change bandEnds (a' 0) σ₂ = addEnds (bandEnds (a' 1) σ₃) _ _ ν μ
    rw [hends₀ σ₂, hends₁ σ₃]
    exact hst₂

end StatedTangle

end Skein
