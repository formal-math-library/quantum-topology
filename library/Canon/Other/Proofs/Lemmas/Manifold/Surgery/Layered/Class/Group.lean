import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Mathlib.GroupTheory.Congruence.Basic

/-!
# The group of words of positive twists up to the layered moves

Words of positive bands are identified when they may replace one another anywhere inside a word
without changing the Kirby class of the layered link. Cancellation makes the quotient a group. At
the lower end more is allowed: two words are equivalent below when they may replace one another at
the start of a word. This relation is invariant under multiplication from the right only.

## Main definitions

* `LayerCollar.HasTwistMoves o c`: the layered moves hold for the collar;
* `LayerCollar.TwistGroup hm`: the group of words of positive bands;
* `LayerCollar.HasTwistMoves.LowerEquivalent`: equivalence at the lower end.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F}

omit [T2Space F] in
/-- The inverse of an orientation-preserving diffeomorphism preserves orientations. -/
theorem IsOrientationPreserving.diffeomorph_symm {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (h : IsOrientationPreserving o o φ) : IsOrientationPreserving o o φ.symm := fun y => by
  have hy := h (φ.symm y)
  rw [φ.apply_symm_apply] at hy
  refine hy.symm fun v => ?_
  have hc : mfderiv (𝓡 2) (𝓡 2) (φ ∘ φ.symm) y =
      (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm y)).comp (mfderiv (𝓡 2) (𝓡 2) φ.symm y) :=
    mfderiv_comp y (φ.mdifferentiable (by simp) _) (φ.symm.mdifferentiable (by simp) y)
  rw [show (φ ∘ φ.symm : F → F) = id from funext φ.apply_symm_apply, mfderiv_id] at hc
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hc).symm

namespace SignedBand

/-- A twist preserves orientations. -/
theorem isOrientationPreserving_twist (o : ManifoldOrientation (𝓡 2) F) (b : SignedBand F) :
    IsOrientationPreserving o o b.twist :=
  Band.isOrientationPreserving_twist o b.isAnnularBand _

/-- A band preserving the orientation, with a sign. -/
abbrev Positive (o : ManifoldOrientation (𝓡 2) F) : Type := {b : SignedBand F // b.IsPositive o}

namespace Positive

/-- The image of a positive band. -/
def map (b : Positive o) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hφ : IsOrientationPreserving o o φ) :
    Positive o :=
  ⟨b.1.map φ, b.2.map hφ⟩

/-- The same band with the other sign. -/
def inverse (b : Positive o) : Positive o := ⟨b.1.inverse, b.2⟩

/-- The composite of the twists of a word of positive bands. -/
abbrev twists (l : List (Positive o)) : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F :=
  TwistWord.toDiffeomorph (l.map Subtype.val)

/-- Every word of positive bands preserves orientations. -/
theorem isOrientationPreserving_twists (l : List (Positive o)) :
    IsOrientationPreserving o o (twists l) := by
  induction l with
  | nil => exact isOrientationPreserving_id o
  | cons b l ih =>
    exact ih.comp (b.1.isOrientationPreserving_twist o)
      ((twists l).mdifferentiable (by simp)) (b.1.twist.mdifferentiable (by simp))

/-- The twists of a concatenation. -/
theorem twists_append_apply (u v : List (Positive o)) (p : F) :
    twists (u ++ v) p = twists v (twists u p) := by
  rw [twists, List.map_append, TwistWord.toDiffeomorph_append]

/-- The twists of a concatenation on sets. -/
theorem image_twists_append (u v : List (Positive o)) (S : Set F) :
    twists (u ++ v) '' S = twists v '' (twists u '' S) := by
  rw [image_image]
  exact image_congr fun p _ => twists_append_apply u v p

end Positive

end SignedBand

namespace LayerCollar

open SignedBand (Positive)

/-- The moves of layered links of positive words hold for the collar. -/
structure HasTwistMoves (o : ManifoldOrientation (𝓡 2) F) (c : LayerCollar F) : Prop where
  /-- A twist slides past the next one. -/
  slide : ∀ (u v : List (Positive o)) (a b : Positive o),
    c.Equivalent (u.map (↑) ++ (a : SignedBand F) :: (b : SignedBand F) :: v.map (↑))
      (u.map (↑) ++ (b : SignedBand F) :: (a : SignedBand F).map (b : SignedBand F).twist ::
        v.map (↑))
  /-- A twist and its inverse cancel. -/
  cancel : ∀ (u v : List (Positive o)) (b : Positive o),
    c.Equivalent (u.map (↑) ++ (b : SignedBand F) :: (b : SignedBand F).inverse :: v.map (↑))
      (u.map (↑) ++ v.map (↑))
  /-- A band may be moved by an isotopy of the surface. -/
  isotopy : ∀ (u v : List (Positive o)) (b : Positive o) (h : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F),
    IsCompactlyIsotopicToId (𝓡 2) h →
      c.Equivalent (u.map (↑) ++ (b : SignedBand F) :: v.map (↑))
        (u.map (↑) ++ (b : SignedBand F).map h :: v.map (↑))
  /-- Bands with one core and one sign may be exchanged. -/
  exchange : ∀ (u v : List (Positive o)) (a b : Positive o),
    a.1.core.range = b.1.core.range → a.1.sign = b.1.sign →
      c.Equivalent (u.map (↑) ++ (a : SignedBand F) :: v.map (↑))
        (u.map (↑) ++ (b : SignedBand F) :: v.map (↑))
  /-- A lowest twist round a disc is removed. -/
  disc : ∀ (v : List (Positive o)) (b : Positive o), c.BoundsDiscBelow b.1.core →
    c.Equivalent ((b : SignedBand F) :: v.map (↑)) (v.map (↑))
  /-- Two lowest meridians round a curve reverse the twist along it. -/
  meridians : ∀ (v : List (Positive o)) (a e : Positive o), a.1.sign = e.1.sign →
    a.1.core.MeetsOnce e.1.core → c.BoundsDiscBelow a.1.core →
      c.Equivalent ((e : SignedBand F) :: (a : SignedBand F) :: (a : SignedBand F) :: v.map (↑))
        ((e : SignedBand F).inverse :: v.map (↑))
  /-- A lowest pair of opposite twists along an annulus is removed. -/
  annulus : ∀ (v : List (Positive o)) (a b : Positive o), a.1.sign ≠ b.1.sign →
    c.CoboundAnnulusBelow a.1.core b.1.core →
      c.Equivalent ((a : SignedBand F) :: (b : SignedBand F) :: v.map (↑)) (v.map (↑))

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Kirby equivalence of layered links is an equivalence relation. -/
theorem equivalence_equivalent (c : LayerCollar F) : Equivalence c.Equivalent where
  refl _ := Relation.EqvGen.refl _
  symm h := Relation.EqvGen.symm _ _ h
  trans h h' := Relation.EqvGen.trans _ _ _ h h'

/-- Words which may replace one another inside every word of positive bands. -/
def wordCon (o : ManifoldOrientation (𝓡 2) F) (c : LayerCollar F) :
    Con (FreeMonoid (Positive o)) where
  r w w' := ∀ u v : FreeMonoid (Positive o),
    c.Equivalent ((u * w * v).toList.map (↑)) ((u * w' * v).toList.map (↑))
  iseqv := ⟨fun _ _ _ => c.equivalence_equivalent.refl _,
    fun h u v => c.equivalence_equivalent.symm (h u v),
    fun h h' u v => c.equivalence_equivalent.trans (h u v) (h' u v)⟩
  mul' {w x y z} h h' u v := by
    have h₁ := h u (y * v)
    have h₂ := h' (u * x) v
    simp only [mul_assoc] at h₁ h₂ ⊢
    exact c.equivalence_equivalent.trans h₁ h₂

variable {c : LayerCollar F}

/-- The group of words of positive bands up to replacements. -/
def TwistGroup (_hm : c.HasTwistMoves o) : Type := (wordCon o c).Quotient

instance (hm : c.HasTwistMoves o) : Monoid (TwistGroup hm) :=
  inferInstanceAs (Monoid (wordCon o c).Quotient)

namespace HasTwistMoves

variable (hm : c.HasTwistMoves o)

/-- The element of a word. -/
def word (l : List (Positive o)) : TwistGroup hm :=
  ((FreeMonoid.ofList l : FreeMonoid (Positive o)) : (wordCon o c).Quotient)

/-- The element of one letter. -/
abbrev letter (b : Positive o) : TwistGroup hm := hm.word [b]

theorem word_nil : hm.word [] = 1 := rfl

theorem word_append (u v : List (Positive o)) : hm.word (u ++ v) = hm.word u * hm.word v := rfl

theorem word_cons (b : Positive o) (v : List (Positive o)) :
    hm.word (b :: v) = hm.letter b * hm.word v := rfl

/-- Every element comes from a word. -/
theorem exists_word_eq (g : TwistGroup hm) : ∃ l, hm.word l = g :=
  Con.induction_on g fun l => ⟨l.toList, rfl⟩

/-- Words give one element when they may replace one another. -/
theorem word_eq_iff {l l' : List (Positive o)} :
    hm.word l = hm.word l' ↔ ∀ u v : List (Positive o),
      c.Equivalent ((u ++ l ++ v).map (↑)) ((u ++ l' ++ v).map (↑)) :=
  (wordCon o c).eq

/-- A twist slides past the next one. -/
theorem word_slide (a b : Positive o) :
    hm.word [a, b] = hm.word [b, a.map b.1.twist (b.1.isOrientationPreserving_twist o)] :=
  hm.word_eq_iff.2 fun u v => by
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    exact hm.slide u v a b

/-- A twist and its inverse cancel. -/
theorem letter_mul_inverse (b : Positive o) : hm.letter b * hm.letter b.inverse = 1 :=
  hm.word_eq_iff.2 fun u v => by
    simpa [Positive.inverse, FreeMonoid.toList_one] using hm.cancel u v b

omit [T2Space F] in
/-- Reversing a sign twice gives back the band. -/
theorem _root_.Canon.SignedBand.Positive.inverse_inverse (b : Positive o) :
    b.inverse.inverse = b := by
  apply Subtype.ext
  show (⟨b.1.band, _, - -b.1.sign⟩ : SignedBand F) = b.1
  simp only [neg_neg]

/-- The inverse twist cancels also from the left. -/
theorem letter_inverse_mul (b : Positive o) : hm.letter b.inverse * hm.letter b = 1 := by
  have h := hm.letter_mul_inverse b.inverse
  rwa [b.inverse_inverse] at h

/-- Every element is a unit. -/
theorem isUnit (g : TwistGroup hm) : IsUnit g := by
  obtain ⟨l, rfl⟩ := hm.exists_word_eq g
  induction l with
  | nil => exact isUnit_one
  | cons b l ih =>
    rw [word_cons]
    exact IsUnit.mul ⟨⟨_, _, hm.letter_mul_inverse b, hm.letter_inverse_mul b⟩, rfl⟩ ih

end HasTwistMoves

instance (hm : c.HasTwistMoves o) : Group (TwistGroup hm) := groupOfIsUnit hm.isUnit

namespace HasTwistMoves

variable (hm : c.HasTwistMoves o)

/-- The inverse band gives the inverse element. -/
theorem letter_inverse (b : Positive o) : hm.letter b.inverse = (hm.letter b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hm.letter_mul_inverse b)

/-- Bands with one core up to isotopy and one sign give one element. -/
theorem letter_eq_of_isotopic {a b : Positive o} {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (hab : h '' a.1.core.range = b.1.core.range)
    (hs : a.1.sign = b.1.sign) : hm.letter a = hm.letter b := by
  obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
  set a' := a.map φ hh.isOrientationPreserving
  refine hm.word_eq_iff.2 fun u v => ?_
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    List.nil_append]
  exact c.equivalence_equivalent.trans (hm.isotopy u v a φ hh)
    (hm.exchange u v a' b ((a.1.range_core_map φ).trans hab) hs)

/-- Bands with one core and one sign give one element. -/
theorem letter_eq_of_range {a b : Positive o} (hab : a.1.core.range = b.1.core.range)
    (hs : a.1.sign = b.1.sign) : hm.letter a = hm.letter b :=
  hm.letter_eq_of_isotopic (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
    (by rw [image_id, hab]) hs

/-- A letter moves to the start of a word as its image under the inverse of the word. -/
theorem word_mul_letter (l : List (Positive o)) {a b : Positive o}
    (hab : Positive.twists l '' a.1.core.range = b.1.core.range) (hs : a.1.sign = b.1.sign) :
    hm.word l * hm.letter b = hm.letter a * hm.word l := by
  induction l generalizing a with
  | nil =>
    rw [hm.word_nil, one_mul, mul_one]
    exact (hm.letter_eq_of_range (by rw [← hab]; exact (image_id _).symm) hs).symm
  | cons x l ih =>
    set a' := a.map x.1.twist (x.1.isOrientationPreserving_twist o)
    have h1 : hm.letter a * hm.letter x = hm.letter x * hm.letter a' := hm.word_slide a x
    have h2 : hm.word l * hm.letter b = hm.letter a' * hm.word l := by
      refine ih ?_ hs
      rw [show a'.1.core.range = x.1.twist '' a.1.core.range from a.1.range_core_map _]
      exact (Positive.image_twists_append [x] l a.1.core.range).symm.trans hab
    rw [word_cons, mul_assoc, h2, ← mul_assoc, ← h1, mul_assoc]

/-! ### The lower end -/

/-- The elements may replace one another at the start of every word. -/
def LowerEquivalent (g g' : TwistGroup hm) : Prop :=
  ∃ l l', hm.word l = g ∧ hm.word l' = g' ∧
    ∀ v : List (Positive o), c.Equivalent ((l ++ v).map (↑)) ((l' ++ v).map (↑))

/-- Any words of the two elements may be used. -/
theorem lowerEquivalent_word_iff {l l' : List (Positive o)} :
    hm.LowerEquivalent (hm.word l) (hm.word l') ↔
      ∀ v : List (Positive o), c.Equivalent ((l ++ v).map (↑)) ((l' ++ v).map (↑)) := by
  refine ⟨?_, fun h => ⟨l, l', rfl, rfl, h⟩⟩
  rintro ⟨m, m', hl, hl', h⟩ v
  have e₁ := hm.word_eq_iff.1 hl [] v
  have e₂ := hm.word_eq_iff.1 hl' [] v
  simp only [List.nil_append] at e₁ e₂
  exact c.equivalence_equivalent.trans (c.equivalence_equivalent.symm e₁)
    (c.equivalence_equivalent.trans (h v) e₂)

theorem LowerEquivalent.refl (g : TwistGroup hm) : hm.LowerEquivalent g g := by
  obtain ⟨l, rfl⟩ := hm.exists_word_eq g
  exact hm.lowerEquivalent_word_iff.2 fun _ => c.equivalence_equivalent.refl _

variable {hm}

theorem LowerEquivalent.symm {g g' : TwistGroup hm} (h : hm.LowerEquivalent g g') :
    hm.LowerEquivalent g' g := by
  obtain ⟨l, l', rfl, rfl, h⟩ := h
  exact ⟨l', l, rfl, rfl, fun v => c.equivalence_equivalent.symm (h v)⟩

theorem LowerEquivalent.trans {g g' g'' : TwistGroup hm} (h : hm.LowerEquivalent g g')
    (h' : hm.LowerEquivalent g' g'') : hm.LowerEquivalent g g'' := by
  obtain ⟨l, l', rfl, rfl, h⟩ := h
  obtain ⟨m, rfl⟩ := hm.exists_word_eq g''
  rw [lowerEquivalent_word_iff] at h' ⊢
  exact fun v => c.equivalence_equivalent.trans (h v) (h' v)

/-- Equivalence at the lower end is kept by multiplication from the right. -/
theorem LowerEquivalent.mul_right {g g' : TwistGroup hm} (h : hm.LowerEquivalent g g')
    (k : TwistGroup hm) : hm.LowerEquivalent (g * k) (g' * k) := by
  obtain ⟨l, l', rfl, rfl, h⟩ := h
  obtain ⟨m, rfl⟩ := hm.exists_word_eq k
  exact ⟨l ++ m, l' ++ m, rfl, rfl, fun v => by simpa only [List.append_assoc] using h (m ++ v)⟩

variable (hm)

/-- A lowest twist round a disc is removed. -/
theorem lowerEquivalent_of_disc {a : Positive o} (ha : c.BoundsDiscBelow a.1.core) :
    hm.LowerEquivalent (hm.letter a) 1 :=
  hm.lowerEquivalent_word_iff.2 fun v => by simpa using hm.disc v a ha

/-- Two lowest meridians round a curve reverse the twist along it. -/
theorem lowerEquivalent_of_meridians {a e : Positive o} (hs : a.1.sign = e.1.sign)
    (h : a.1.core.MeetsOnce e.1.core) (ha : c.BoundsDiscBelow a.1.core) :
    hm.LowerEquivalent (hm.letter e * hm.letter a * hm.letter a) (hm.letter e)⁻¹ := by
  rw [← hm.letter_inverse]
  exact hm.lowerEquivalent_word_iff.2 fun v => by
    simpa [Positive.inverse] using hm.meridians v a e hs h ha

/-- A lowest pair of opposite twists along an annulus is removed. -/
theorem lowerEquivalent_of_annulus {a b : Positive o} (hs : a.1.sign = b.1.sign)
    (h : c.CoboundAnnulusBelow a.1.core b.1.core) :
    hm.LowerEquivalent (hm.letter a * (hm.letter b)⁻¹) 1 := by
  rw [← hm.letter_inverse]
  exact hm.lowerEquivalent_word_iff.2 fun v => by
    refine hm.annulus v a b.inverse ?_ h
    simp [Positive.inverse, SignedBand.inverse, hs]

end HasTwistMoves

end LayerCollar

end Canon
