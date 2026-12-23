/-
The linking functional on the tangles of the thickened plane, at twelfth roots of unity.
-/
import Canon.Lemmas.Skein.RibbonTripleLinking
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.RibbonGrid

/-!
# The linking functional on the tangles of the thickened plane

The Euclidean plane has no boundary, so a stated boundary tangle of the thickened plane has no
ends, whatever the end locus: it is a framed link, and the identification of the thickened plane
with `ℝ³` makes it a framed link of `ℝ³`.  For a unit `A` of a commutative ring with
`A ^ 12 = 1` the linking value `(-A² - A⁻²) ^ c * (-A³) ^ σ` of this link, with `c` its number
of components and `σ` its total self-linking number modulo `4`, is an isotopy invariant of the
tangle which satisfies the skein relation `T₊ = A T_A + A⁻¹ T_B` for the crossings of two
vertical ribbons and the relation `T ⊔ O = -(A² + A⁻²) T` for trivial loops, both written out
in terms of the standard pictures in oriented coordinate balls.

At a primitive twelfth root of unity the values are units and the two smoothings of every
crossing have opposite values: the skein relation of vertical ribbons tells `A` from `A⁻¹`.

## Main definitions and results

* `Skein.RibbonLinking.arcs_eq_zero`: a tangle of the thickened plane has no component with
  ends.
* `Skein.RibbonLinking.link T`: the framed link of `ℝ³` of a tangle `T` of the thickened plane.
* `Skein.RibbonLinking.value R A T`: its linking value, and `Skein.RibbonLinking.classValue`, the
  same on isotopy classes.
* `Skein.RibbonLinking.value_crossing`, `Skein.RibbonLinking.value_loop`: the two relations.
* `Skein.RibbonLinking.exists_linearMap`: the linear form on the free module on isotopy classes
  of tangles, at a primitive twelfth root of unity, with all the properties used to tell `A`
  from `A⁻¹`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace RibbonLinking

variable {X : Set (EuclideanSpace ℝ (Fin 2))} {L : Type*}

/-! ### Tangles of the thickened plane are framed links -/

/-- A tangle of the thickened plane has no component with ends: the thickened plane has no
boundary. -/
theorem arcs_eq_zero {n m : ℕ} {c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : IsTangleParam (𝓡 2) X c a) :
    m = 0 := by
  by_contra hm
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
  have hb := (h.1.2.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ (0, 0) hmem).2 (Or.inl rfl)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb

/-- The points of a tangle of the thickened plane are swept out by a family of annuli. -/
theorem exists_isBandFamily (T : StatedTangle (𝓡 2) X L) :
    ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c ∧ T.1.1 = bandSet c := by
  obtain ⟨n, m, c, a, σ, h, hT, -⟩ := T.2
  obtain rfl := arcs_eq_zero h
  exact ⟨n, c, h.1.1, hT.trans (bandSystemSet_fin_zero_right c a)⟩

/-- The framed link of `ℝ³` of a tangle of the thickened plane: its image under the
identification of the thickened plane with `ℝ³`. -/
def link (T : StatedTangle (𝓡 2) X L) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨joinEuclidean '' T.1.1, by
    obtain ⟨n, c, hc, hT⟩ := exists_isBandFamily T
    exact ⟨n, fun i p => joinEuclidean (c i p),
      hc.comp_of_preserves contMDiff_joinEuclidean injective_joinEuclidean
        preserves_joinEuclidean, by rw [hT, bandSet_comp]⟩⟩

/-- The points of the framed link of a tangle. -/
theorem coe_link (T : StatedTangle (𝓡 2) X L) :
    (link T : Set (EuclideanSpace ℝ (Fin 3))) = joinEuclidean '' T.1.1 :=
  rfl

/-- Isotopic tangles of the thickened plane have framed links of `ℝ³` joined by an isotopy of
bands. -/
theorem bandIsotopic_link {T T' : StatedTangle (𝓡 2) X L} (h : T.IsotopicB T') :
    (link T).BandIsotopic (link T') := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  obtain rfl := arcs_eq_zero (hpar 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨n, fun u i p => joinEuclidean (c u i p),
    fun i => contMDiff_joinEuclidean.comp (hsm.1 i),
    fun u hu => (hpar u hu).1.1.comp_of_preserves contMDiff_joinEuclidean
      injective_joinEuclidean preserves_joinEuclidean, ?_, ?_⟩
  · rw [coe_link, hT, bandSystemSet_fin_zero_right, bandSet_comp]
  · rw [coe_link, hT', bandSystemSet_fin_zero_right, bandSet_comp]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The linking value of a tangle of the thickened plane: the element
`(-A² - A⁻²) ^ c * (-A³) ^ σ`, with `c` the number of components of the tangle and `σ` the
total self-linking number modulo `4` of its framed link of `ℝ³`. -/
def value (T : StatedTangle (𝓡 2) X L) : R :=
  linkingValue R A 1 (link T)

variable {R A}

/-- Isotopic tangles have the same linking value. -/
theorem value_eq_of_isotopicB {T T' : StatedTangle (𝓡 2) X L} (h : T.IsotopicB T') :
    value R A T = value R A T' := by
  have hb := bandIsotopic_link h
  unfold value linkingValue
  rw [hb.isotopic.numComponents_eq, hb.selfLinking_eq]

variable (X L R A) in
/-- The linking value of an isotopy class of tangles of the thickened plane. -/
def classValue (c : StatedTangle.Class (𝓡 2) X L) : R :=
  Quot.lift (value R A) (fun _ _ h => value_eq_of_isotopicB h) c

/-- The linking value of the class of a tangle. -/
theorem classValue_mk (T : StatedTangle (𝓡 2) X L) :
    classValue X L R A (Quot.mk _ T) = value R A T :=
  rfl

/-! ### The crossing of two vertical ribbons -/

/-- **The table of a crossing of vertical ribbons in the thickened plane.**  Let three tangles
of the thickened plane coincide outside an oriented coordinate ball, in which they are the
standard crossing of two vertical ribbons, of which the two ribbons are lengthwise pieces of
bands of the first tangle, its `A`-smoothing and its `B`-smoothing.  Then the numbers of
components `c` and the total self-linking numbers `σ` modulo `4` of their framed links of `ℝ³`
are related as in one of the three rows of the table of `Skein.linkingValue_skein` for the sign
`1`: `c_A + 1 = c₊ = c_B + 1`, `σ_A = σ₊ - 1`, `σ_B = σ₊ + 1`; or `c_A = c₊ + 1`,
`c_B = c₊`, `σ_A = σ_B = σ₊ - 1`; or `c_A = c₊`, `c_B = c₊ + 1`, `σ_A = σ_B = σ₊ + 1`. -/
theorem link_cases {Tp TA TB : StatedTangle (𝓡 2) X L}
    (h : ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
          (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
        IsTangleParam (𝓡 2) X c a ∧ Tp.1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
      Tp.1.1 ∩ φ '' standardBall =
        φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
            standardBall) ∧
      TA.1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩
          standardBall) ∧
      TB.1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩
          standardBall) ∧
      Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall ∧
      Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall ∧
      Tp.1.2 = TA.1.2 ∧ Tp.1.2 = TB.1.2) :
    ((link TA).numComponentsB + 1 = (link Tp).numComponentsB ∧
        (link TB).numComponentsB + 1 = (link Tp).numComponentsB ∧
        (link TA).selfLinking = (link Tp).selfLinking - (1 : ℤ) ∧
        (link TB).selfLinking = (link Tp).selfLinking + (1 : ℤ)) ∨
      ((link TA).numComponentsB = (link Tp).numComponentsB + 1 ∧
        (link TB).numComponentsB = (link Tp).numComponentsB ∧
        (link TA).selfLinking = (link Tp).selfLinking - (1 : ℤ) ∧
        (link TB).selfLinking = (link Tp).selfLinking - (1 : ℤ)) ∨
      ((link TA).numComponentsB = (link Tp).numComponentsB ∧
        (link TB).numComponentsB = (link Tp).numComponentsB + 1 ∧
        (link TA).selfLinking = (link Tp).selfLinking + (1 : ℤ) ∧
        (link TB).selfLinking = (link Tp).selfLinking + (1 : ℤ)) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hTp, hover, hunder⟩, hP, h0, hi, hout0, houti, -, -⟩ :=
    h
  obtain rfl := arcs_eq_zero hpar
  have hφ' := hφ.comp contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
      IsCrossStrip (fun i p => joinEuclidean (c i p)) (joinEuclidean ∘ φ) σ := by
    rintro σ (⟨i, t₀, c₁, e₁, hc, he, hh⟩ | ⟨j, -⟩)
    · exact ⟨i, t₀, c₁, e₁, hc, he,
        fun t ht s hs => congrArg joinEuclidean (hh t ht s hs)⟩
    · exact j.elim0
  have key : ∀ (U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (P : Set (EuclideanSpace ℝ (Fin 3))),
      U ∩ φ '' standardBall = φ '' (P ∩ standardBall) →
      joinEuclidean '' U ∩ (joinEuclidean ∘ φ) '' standardBall =
        (joinEuclidean ∘ φ) '' (P ∩ standardBall) := by
    intro U P hU
    rw [image_comp, image_comp, ← image_inter injective_joinEuclidean, hU]
  have keyd : ∀ U V : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
      U \ φ '' standardBall = V \ φ '' standardBall →
      joinEuclidean '' U \ (joinEuclidean ∘ φ) '' standardBall =
        joinEuclidean '' V \ (joinEuclidean ∘ φ) '' standardBall := by
    intro U V hUV
    rw [image_comp, ← image_sdiff injective_joinEuclidean,
      ← image_sdiff injective_joinEuclidean, hUV]
  exact ribbonTriple_selfLinking_cases hφ'.contDiff hφ'.2.2 (e := 1) (Or.inl rfl)
    (fun p => by rw [Int.cast_one, one_mul]; exact hφ'.det3_pos p)
    (hpar.1.1.comp_of_preserves contMDiff_joinEuclidean injective_joinEuclidean
      preserves_joinEuclidean)
    (by rw [coe_link, hTp, bandSystemSet_fin_zero_right, bandSet_comp])
    (hstrip _ hover) (hstrip _ hunder)
    (key _ _ hP) (key _ _ h0) (key _ _ hi) (keyd _ _ hout0) (keyd _ _ houti)

/-- **The skein relation for the linking values of the tangles of the thickened plane.**  If
`A ^ 12 = 1` and three tangles of the thickened plane are a crossing of two vertical ribbons, its
`A`-smoothing and its `B`-smoothing, in the standard pictures of an oriented coordinate ball,
then their linking values satisfy `f T₊ = A f T_A + A⁻¹ f T_B`. -/
theorem value_crossing (hA : A ^ 12 = 1) {Tp TA TB : StatedTangle (𝓡 2) X L}
    (h : (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
          (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
        IsTangleParam (𝓡 2) X c a ∧ Tp.1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
        (IsCrossStrip c φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
          IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
            (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
      Tp.1.1 ∩ φ '' standardBall =
        φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
          {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
            standardBall) ∧
      TA.1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩
          standardBall) ∧
      TB.1.1 ∩ φ '' standardBall =
        φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩
          standardBall) ∧
      Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall ∧
      Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall ∧
      Tp.1.2 = TA.1.2 ∧ Tp.1.2 = TB.1.2)) :
    value R A Tp = (A : R) * value R A TA + ((A⁻¹ : Rˣ) : R) * value R A TB :=
  linkingValue_skein hA (Or.inl rfl) (link_cases h)

/-! ### The trivial loop -/

/-- **The trivial loop relation for the linking values of the tangles of the thickened plane.**
If the tangle `T'` is the union of the tangle `T` and the image of the standard flat annulus
under an oriented coordinate ball whose image of the standard ball misses `T`, then
`f T' = -(A² + A⁻²) f T`. -/
theorem value_loop {T T' : StatedTangle (𝓡 2) X L}
    (h : (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
      Disjoint (φ '' standardBall) T.1.1 ∧
      T'.1.1 = T.1.1 ∪ φ '' standardAnnulus ∧ T'.1.2 = T.1.2)) :
    value R A T' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * value R A T) := by
  obtain ⟨φ, hφ, hdisj, hT', -⟩ := h
  have htriv : IsTrivialUnion (Manifold.Orientation.euclidean 3) (link T) (link T') :=
    ⟨joinEuclidean ∘ φ,
      hφ.comp contMDiff_joinEuclidean injective_joinEuclidean preserves_joinEuclidean,
      by rw [image_comp, coe_link]; exact (disjoint_image_iff injective_joinEuclidean).2 hdisj,
      by rw [coe_link, coe_link, hT', image_union, image_comp]⟩
  exact linkingValue_trivialUnion 1 htriv.numComponentsB htriv.selfLinking_eq

variable (X L R A) in
/-- The linking value of the empty tangle is `1`. -/
theorem value_emptyTangle : value R A (RibbonCurl.emptyTangle X L) = 1 := by
  have h : link (RibbonCurl.emptyTangle X L) = ∅ :=
    FramedLink.ext (by rw [coe_link]; exact image_empty _)
  rw [value, h, linkingValue_empty]

/-! ### Primitive twelfth roots of unity -/

/-- At a primitive twelfth root of unity `A`, a root of `A⁴ - A² + 1`, the linking value of
every framed link of `ℝ³` is a unit. -/
theorem isUnit_linkingValue (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : IsUnit (linkingValue R A 1 K) := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hδ : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = -1 := by
    linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * hA +
      ((A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) + (A : R) ^ 2 - (A : R) * ((A⁻¹ : Rˣ) : R) - 1) * hab
  unfold linkingValue
  rw [hδ]
  exact ((isUnit_one.neg).pow _).mul ((linkingUnit R A 1).isUnit.pow _)

/-- At a primitive twelfth root of unity `A`, a root of `A⁴ - A² + 1`, if three framed links of
`ℝ³` are related as in one of the three rows of the table of `Skein.linkingValue_skein` for the
sign `1`, then the two smoothings have opposite linking values. -/
theorem linkingValue_smoothings (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0)
    {Lp L0 Li : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : (L0.numComponentsB + 1 = Lp.numComponentsB ∧
        Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - (1 : ℤ) ∧
        Li.selfLinking = Lp.selfLinking + (1 : ℤ)) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - (1 : ℤ) ∧
        Li.selfLinking = Lp.selfLinking - (1 : ℤ)) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + (1 : ℤ) ∧
        Li.selfLinking = Lp.selfLinking + (1 : ℤ))) :
    linkingValue R A 1 Li = -linkingValue R A 1 L0 := by
  set a : R := (A : R) with ha
  set b : R := ((A⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6 : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * hA
  have hA12 : A ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination (a ^ 6 - 1) * h6
  have hδ : -a ^ 2 - b ^ 2 = -1 := by
    linear_combination (-b ^ 2) * hA + (a ^ 3 * b + a ^ 2 - a * b - 1) * hab
  have hκ2 : ((linkingUnit R A 1 ^ (2 : ℤ) : Rˣ) : R) = -1 := by
    have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -a ^ 3 := by
      simp [linkingUnit, ha]
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hκ]
    linear_combination h6
  unfold linkingValue
  rw [← ha, ← hb, hδ]
  rcases h with ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩
  · have hs : Li.selfLinking = L0.selfLinking + ((2 : ℤ) : ZMod 4) := by
      rw [s0, si]
      push_cast
      ring
    rw [linkingUnit_pow_val hA12 1 hs, hκ2, show Li.numComponentsB = L0.numComponentsB by omega]
    ring
  · rw [si, ← s0, c0, ci, pow_succ]
    ring
  · rw [si, ← s0, c0, ci, pow_succ]
    ring

/-! ### The linear form -/

/-- **The linking form on the tangles of the thickened plane tells `A` from `A⁻¹`.**  Let `A` be
a primitive twelfth root of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  On the free
module on the isotopy classes of the tangles of the thickened plane, with any end locus and any
labels, there is a linear form `g` such that

* `g` is `1` on the empty tangle and a unit on every tangle;
* for a crossing of two vertical ribbons `T₊`, its `A`-smoothing `T_A` and its `B`-smoothing
  `T_B`, in the standard pictures of an oriented coordinate ball, `g` vanishes on the skein
  expression `T₊ - A T_A - A⁻¹ T_B` and does not vanish on the expression
  `T₊ - A⁻¹ T_A - A T_B` with `A` and `A⁻¹` exchanged;
* `g` vanishes on the expression `T ⊔ O + (A² + A⁻²) T` for the union of `T` with a trivial
  loop, the image of the standard flat annulus under an oriented coordinate ball whose image of
  the standard ball misses `T`.

The form sends a tangle with `c` components, whose framed link of `ℝ³` has total self-linking
number `σ` modulo `4`, to `(-1) ^ c * (-A³) ^ σ`. -/
theorem exists_linearMap (X : Set (EuclideanSpace ℝ (Fin 2))) (L : Type*) {R : Type*}
    [CommRing R] (A : Rˣ) (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1) :
    ∃ g : (StatedTangle.Class (𝓡 2) X L →₀ R) →ₗ[R] R,
      g (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L)
        (Quot.mk _ (RibbonCurl.emptyTangle X L)) 1) = 1 ∧
      (∀ T : StatedTangle (𝓡 2) X L,
        IsUnit (g (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ T) 1))) ∧
      (∀ Tp TA TB : StatedTangle (𝓡 2) X L,
        (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
          IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
          (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
              (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
            IsTangleParam (𝓡 2) X c a ∧ Tp.1.1 = bandSystemSet c a ∧
            (IsCrossStrip c φ (fun p : ℝ × ℝ =>
                (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
              IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
                (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3)))) ∧
            (IsCrossStrip c φ (fun p : ℝ × ℝ =>
                (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))) ∨
              IsArcCrossStrip a φ (fun p : ℝ × ℝ =>
                (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))) ∧
          Tp.1.1 ∩ φ '' standardBall =
            φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
              {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩
                standardBall) ∧
          TA.1.1 ∩ φ '' standardBall =
            φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩
              standardBall) ∧
          TB.1.1 ∩ φ '' standardBall =
            φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩
              standardBall) ∧
          Tp.1.1 \ φ '' standardBall = TA.1.1 \ φ '' standardBall ∧
          Tp.1.1 \ φ '' standardBall = TB.1.1 \ φ '' standardBall ∧
          Tp.1.2 = TA.1.2 ∧ Tp.1.2 = TB.1.2) →
        g (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ Tp) 1 -
            (A : R) • Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ TA) 1 -
            ((A⁻¹ : Rˣ) : R) •
              Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ TB) 1) = 0 ∧
          g (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ Tp) 1 -
            ((A⁻¹ : Rˣ) : R) •
              Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ TA) 1 -
            (A : R) • Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ TB) 1) ≠
              0) ∧
      ∀ T T' : StatedTangle (𝓡 2) X L,
        (∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ,
          IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
          Disjoint (φ '' standardBall) T.1.1 ∧
          T'.1.1 = T.1.1 ∪ φ '' standardAnnulus ∧ T'.1.2 = T.1.2) →
        g (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ T') 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ T) 1) = 0 := by
  set a : R := (A : R) with ha
  set b : R := ((A⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6' : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * hA
  have hA12 : A ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination (a ^ 6 - 1) * h6'
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    linear_combination b ^ 2 * hA + (-(a ^ 3 * b) - a ^ 2 + a * b + 1) * hab
  have hg : ∀ T : StatedTangle (𝓡 2) X L,
      Finsupp.linearCombination R (classValue X L R A)
        (Finsupp.single (α := StatedTangle.Class (𝓡 2) X L) (Quot.mk _ T) 1) =
        value R A T := fun T =>
    (Finsupp.linearCombination_single R 1 _).trans (one_smul _ _)
  refine ⟨Finsupp.linearCombination R (classValue X L R A), ?_, fun T => ?_,
    fun Tp TA TB h => ⟨?_, ?_⟩, fun T T' h => ?_⟩
  · rw [hg, value_emptyTangle]
  · rw [hg]
    exact isUnit_linkingValue hA _
  · rw [map_sub, map_sub, map_smul, map_smul, hg, hg, hg, value_crossing hA12 h, smul_eq_mul,
      smul_eq_mul]
    ring
  · rw [map_sub, map_sub, map_smul, map_smul, hg, hg, hg, value_crossing hA12 h, smul_eq_mul,
      smul_eq_mul]
    have hopp : value R A TB = -value R A TA := linkingValue_smoothings hA (link_cases h)
    have hunit : IsUnit (value R A TA) := isUnit_linkingValue hA _
    rw [hopp]
    intro h1
    have h2 : (2 : R) * value R A TA = 0 := by
      have hu : (a - b) * (b - a) = 1 := by linear_combination -hsq + 2 * hab
      linear_combination (b - a) * h1 - (2 * value R A TA) * hu
    have two : (2 : R) = 0 := hunit.mul_left_eq_zero.1 h2
    apply h6
    rw [h6']
    linear_combination -two
  · rw [map_add, map_smul, hg, hg, value_loop h, smul_eq_mul]
    ring

end RibbonLinking

end Skein
