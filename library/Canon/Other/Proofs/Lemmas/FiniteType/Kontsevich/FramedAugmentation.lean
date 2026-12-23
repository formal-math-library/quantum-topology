import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.ConnectSumAugmentation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpInverse

/-!
# The constant weight system on the invariants of framed knots

The weight system with value one on every diagram is multiplicative and kills deframed diagrams
on one circle in positive order. So on a framed knot with framing number `w` it reads only the
framing factor: `(w / 2) ^ n / n!` in order `n`.

## Main results

* `Canon.SpatialFramedLink.IsModifiedKontsevichIntegral.augmentation_eq`: that value.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

open ChordWord

variable {R : Type*} [CommRing R] {X : Skeleton} {n i j : ℕ}

namespace CircleChordSeries

/-- The augmentations of a series acted on are a convolution. -/
theorem augmentation_connectSumAt (c : X.Component) (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R X m) (m : ℕ) :
    FramedChordSpace.augmentation (connectSumAt c z Y m) = ∑ p ∈ Finset.antidiagonal m,
      FramedChordSpace.augmentation (Y p.1) *
        FramedChordSpace.augmentation (component R p.2 z) := by
  rw [connectSumAt, map_sum, ← Finset.sum_attach (Finset.antidiagonal m)]
  exact Finset.sum_congr rfl fun p _ => FramedChordSpace.augmentation_connectSumAt _ _ _ _

end CircleChordSeries

/-- In every order the powers of `Θ` have augmentation one. -/
theorem augmentation_component_thetaSeries_pow (m : ℕ) :
    FramedChordSpace.augmentation (CircleChordSeries.component ℂ m (thetaSeries ^ m)) = 1 := by
  induction m with
  | zero =>
    rw [pow_zero, CircleChordSeries.component, LinearMap.comp_apply,
      GradedCompletion.component_one, if_pos rfl,
      show DirectSum.component ℂ ℕ (CircleChordSpace ℂ) 0 1 = FramedChordSpace.circleOne from
        DirectSum.component.lof_self ℂ (M := CircleChordSpace ℂ) 0 _,
      FramedChordSpace.circleOne, FramedChordSpace.one, FramedChordSpace.closeUpEquiv_ofDiagram]
    exact FramedChordSpace.augmentation_ofDiagram _
  | succ m ih =>
    rw [pow_succ, CircleChordSeries.component_mul', map_sum,
      Finset.sum_eq_single ⟨(m, 1), by simp⟩ ?_ (fun h => absurd (Finset.mem_attach _ _) h)]
    · rw [FramedChordSpace.augmentation_connectSumAt, thetaSeries, CircleChordSeries.component_mk,
        Pi.single_eq_same, FramedChordSpace.augmentation_ofDiagram, mul_one]
      exact ih
    · rintro ⟨⟨a, b⟩, hab⟩ - hne
      have hb : b ≠ 1 := fun hb => hne (Subtype.ext (Prod.ext
        (by have := Finset.mem_antidiagonal.1 hab; simp; omega) hb))
      rw [FramedChordSpace.augmentation_connectSumAt, thetaSeries, CircleChordSeries.component_mk]
      simp [hb]

/-- The framing factor has augmentation `(w / 2) ^ m / m!` in order `m`. -/
theorem augmentation_framingFactor (w : ℤ) (m : ℕ) :
    FramedChordSpace.augmentation (CircleChordSeries.component ℂ m (framingFactor w)) =
      ((w : ℂ) / 2) ^ m / m.factorial := by
  rw [component_framingFactor, map_smul, augmentation_component_thetaSeries_pow, smul_eq_mul,
    mul_one]

/-- A deframed series that starts with the empty circle has augmentation one. -/
theorem augmentation_deframe {ν : UnframedCircleSeries ℂ}
    (hν : UnframedCircleSeries.component ℂ 0 ν = ChordSpace.circleOne) (m : ℕ) :
    FramedChordSpace.augmentation (CircleChordSeries.component ℂ m ν.deframe) =
      if m = 0 then 1 else 0 := by
  rw [UnframedCircleSeries.deframe, CircleChordSeries.component_mk]
  split_ifs with h
  · subst h
    rw [hν, ← ofDiagram_noChords, ChordSpace.deframe_ofDiagram]
    show FramedChordSpace.augmentation (ChordDiagram.deframe ℂ noChords) = 1
    rw [noChords, ChordDiagram.deframe_mk, ChordDiagram.deframeTotal, Fintype.sum_unique,
      show (default : Finset (Fin 0)) = ∅ from rfl, Finset.card_empty, Nat.sub_zero, pow_zero,
      one_mul, DirectSum.component.lof_self]
    refine (congrArg _ ((ChordWord.classOf_congr (Equiv.equivOfIsEmpty _ (Fin 0))
      (fun c => .of_eq rfl)).trans (ChordWord.classOf_word_fin (R := ℂ)
        (X := Skeleton.circle) ⟨fun _ => [], fun a => a.elim0⟩))).trans ?_
    exact FramedChordSpace.augmentation_ofDiagram _
  · exact ChordSpace.augmentation_deframe (Nat.pos_of_ne_zero h) _

end FiniteType

namespace Link

/-- In order zero the preliminary integral of a link is the diagram without chords. -/
theorem IsKontsevichIntegral.apply_zero {L : Link}
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m} (h : L.IsKontsevichIntegral Z) :
    Z 0 = ChordSpace.ofDiagram ℂ (pairingDiagram Fin.elim0) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨-, he⟩ := h.2 0 φ
  have hs : simplex L.curve 0 = Set.univ :=
    Set.eq_univ_of_forall fun t => ⟨fun i => i.elim0, fun i => i.elim0⟩
  simp only [integrand_degree_zero, hs, MeasureTheory.setIntegral_const] at he
  rw [map_sub, he]
  simp [prefactor, MeasureTheory.Measure.real, MeasureTheory.volume_pi,
    MeasureTheory.Measure.pi_empty_univ]

/-- Correcting the maxima keeps the part of order zero. -/
theorem maximaCorrection_zero (L : Link) {ν : UnframedCircleSeries ℂ}
    (hν : UnframedCircleSeries.component ℂ 0 ν = ChordSpace.circleOne)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    L.maximaCorrection ν Y 0 = Y 0 := by
  rw [maximaCorrection]
  induction List.finRange L.numComponents with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, UnframedCircleSeries.connectSumAt_eq_add _
      (UnframedCircleSeries.component_zero_pow hν _), Finset.sum_eq_zero
      (fun p hp => absurd (Finset.mem_filter.1 hp).2 (Nat.not_lt_zero _)), add_zero, ih]

end Link

namespace SpatialFramedLink

/-- One component acted on: the action is that of one series. -/
theorem actOnComponents_eq_of_numComponents_eq_one {F : SpatialFramedLink}
    (hk : F.numComponents = 1) (i : Fin F.numComponents)
    (z : Fin F.numComponents → CircleChordSeries ℂ)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    F.actOnComponents z Y = CircleChordSeries.connectSumAt (.inl i) (z i) Y := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1
    (List.length_finRange.trans hk : (List.finRange F.numComponents).length = 1)
  obtain rfl : a = i := Fin.ext (by omega)
  rw [actOnComponents, ha, List.foldr_cons, List.foldr_nil]

/-- On a framed knot of framing number `w` the constant weight system takes the modified
invariant to `(w / 2) ^ n / n!` in order `n`. -/
theorem IsModifiedKontsevichIntegral.augmentation_eq {F : SpatialFramedLink}
    {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (hJ : F.IsModifiedKontsevichIntegral J) (hk : F.numComponents = 1)
    (i : Fin F.numComponents) (n : ℕ) :
    FramedChordSpace.augmentation (J n) = ((F.framingNumber i : ℂ) / 2) ^ n / n.factorial := by
  obtain ⟨J', H, ν, ⟨Z, H', ν', hZ, hH', hν', rfl⟩, hH, hν, rfl⟩ := hJ
  have h0 : ∀ m, FramedChordSpace.augmentation
      (ChordSpace.deframeOnComponents (F.toLink.maximaCorrection ν' Z m)) =
      if m = 0 then 1 else 0 := by
    intro m
    split_ifs with h
    · subst h
      rw [F.toLink.maximaCorrection_zero (component_zero_nu hH' hν'), hZ.apply_zero,
        FramedChordSpace.augmentation_deframeOnComponents_ofDiagram hk, if_pos rfl]
    · exact FramedChordSpace.augmentation_deframeOnComponents hk h _
  have h1 : ∀ m, FramedChordSpace.augmentation
      (F.actOnComponents (fun i => framingFactor (F.framingNumber i))
        (fun m => ChordSpace.deframeOnComponents (F.toLink.maximaCorrection ν' Z m)) m) =
      ((F.framingNumber i : ℂ) / 2) ^ m / m.factorial := by
    intro m
    rw [actOnComponents_eq_of_numComponents_eq_one hk i,
      CircleChordSeries.augmentation_connectSumAt, Finset.sum_eq_single (0, m)]
    · rw [h0, if_pos rfl, one_mul, augmentation_framingFactor]
    · rintro ⟨a, b⟩ hab hne
      have := Finset.mem_antidiagonal.1 hab
      rw [h0, if_neg fun ha => hne (Prod.ext ha (by simp at ha ⊢; omega)), zero_mul]
    · simp
  rw [actOnComponents_eq_of_numComponents_eq_one hk i,
    CircleChordSeries.augmentation_connectSumAt, Finset.sum_eq_single (n, 0)]
  · rw [h1, augmentation_deframe (component_zero_nu hH hν), if_pos rfl, mul_one]
  · rintro ⟨a, b⟩ hab hne
    have := Finset.mem_antidiagonal.1 hab
    rw [augmentation_deframe (component_zero_nu hH hν), if_neg fun hb => hne
      (Prod.ext (by simp at hb ⊢; omega) hb), mul_zero]
  · simp

end SpatialFramedLink

end Canon
