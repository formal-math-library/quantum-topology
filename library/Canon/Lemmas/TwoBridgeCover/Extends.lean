/-
Maps of the pillowcase that extend to the ball with its two chords.
-/
import Canon.Lemmas.TwoBridgeCover.Shell
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Maps of the pillowcase that extend over the ball with two chords

A map of the sphere extends over the ball when it is the boundary value of a homeomorphism of the
closed ball that carries the two chords onto themselves.  Maps end isotopic to the identity
extend, and so do the torus maps of upper triangular matrices: on the solid torus above the ball
these are the twists along the meridian disc, followed by translations.

## Main definitions and results

* `Knot.TwoBridgeCover.ExtendsOverBall`, with `comp` and `symm`.
* `Knot.TwoBridgeCover.extendsOverBall_of_isEndIsotopic`.
* `Knot.TwoBridgeCover.IsTorusMap.symm`, `Knot.TwoBridgeCover.extendsOverBall_of_isTorusMap`.
-/

open Metric Set Function
open scoped ComplexConjugate

noncomputable section

namespace Knot.TwoBridgeCover

/-- The chords, as a subset of the closed ball. -/
def ballChords : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.val ⁻¹' chords

/-- The point of the sphere, as a point of the closed ball. -/
def toBall (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨q.1, sphere_subset_closedBall q.2⟩

/-- The homeomorphism `A` of the sphere is the boundary value of a homeomorphism of the ball that
carries the two chords onto themselves. -/
def ExtendsOverBall (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (∀ q, e (toBall q) = toBall (A q)) ∧ e '' ballChords = ballChords

variable {A B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- A composite of maps that extend over the ball extends over the ball. -/
theorem ExtendsOverBall.trans (hA : ExtendsOverBall A) (hB : ExtendsOverBall B) :
    ExtendsOverBall (A.trans B) := by
  obtain ⟨e, he, hec⟩ := hA
  obtain ⟨e', he', hec'⟩ := hB
  exact ⟨e.trans e', fun q => by simp [he, he'], by
    rw [show ⇑(e.trans e') = e' ∘ e from rfl, image_comp, hec, hec']⟩

/-- The inverse of a map that extends over the ball extends over the ball. -/
theorem ExtendsOverBall.symm (hA : ExtendsOverBall A) : ExtendsOverBall A.symm := by
  obtain ⟨e, he, hec⟩ := hA
  refine ⟨e.symm, fun q => ?_, ?_⟩
  · rw [Homeomorph.symm_apply_eq, he, A.apply_symm_apply]
  · conv_lhs => rw [← hec]
    rw [← image_comp, e.symm_comp_self, image_id]

/-- A ball cover with boundary value `A ∘ pillow` shows that `A` extends over the ball. -/
theorem extendsOverBall_of_isBallCover {Φ : closedBall (0 : ℂ) 1 × Circle → EuclideanSpace ℝ (Fin 3)}
    {h : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (c : IsBallCover Φ h)
    (hh : ∀ x, h x = A (pillow x)) : ExtendsOverBall A := by
  have hball : ∀ z, ballMap z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    mem_closedBall_zero_iff.2 (norm_ballMap_le z)
  let p : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun z => ⟨ballMap z, hball z⟩
  let p' : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun z => ⟨Φ z, mem_closedBall_zero_iff.2 (c.norm_le z)⟩
  have hp : Continuous p := continuous_ballMap.subtype_mk _
  have hps : Surjective p := fun q => by
    obtain ⟨z, hz⟩ := exists_ballMap_eq (mem_closedBall_zero_iff.1 q.2)
    exact ⟨z, Subtype.ext hz⟩
  have hfib : ∀ z z', p z = p z' ↔ p' z = p' z' := fun z z' => by
    simp only [p, p', Subtype.mk.injEq, ballMap_eq_iff, c.eq_iff]
  choose sec hsec using hps
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => p' (sec q)
  have hg : ∀ z, g (p z) = p' z := fun z => (hfib _ _).1 (hsec _)
  have hgc : Continuous g := by
    refine (hp.isClosedMap.isQuotientMap hp fun q => ⟨_, hsec q⟩).continuous_iff.2 ?_
    exact (c.continuous.subtype_mk _).congr fun z => (hg z).symm
  have hgb : Bijective g := by
    refine ⟨fun q q' hqq => by rw [← hsec q, ← hsec q', (hfib _ _).2 hqq], fun q => ?_⟩
    obtain ⟨z, hz⟩ := c.exists_eq q.1 (mem_closedBall_zero_iff.1 q.2)
    exact ⟨p z, (hg z).trans (Subtype.ext hz)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc, fun q => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := pillow_surjective q
    have h1 : toBall (pillow x) = p (boundary x.1 x.2) :=
      Subtype.ext (ballMap_boundary x.1 x.2).symm
    change g _ = _
    rw [h1, hg, ← hh]
    exact Subtype.ext (c.apply_boundary x.1 x.2)
  · change g '' ballChords = ballChords
    have h1 : ballChords = p '' {z | flip z = z} := by
      ext q
      rw [ballChords, mem_preimage, ← ballMap_image_fixed]
      exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, Subtype.ext e⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, congrArg Subtype.val e⟩⟩
    have h2 : ballChords = p' '' {z | flip z = z} := by
      ext q
      rw [ballChords, mem_preimage, ← c.image_fixed]
      exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, Subtype.ext e⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, congrArg Subtype.val e⟩⟩
    conv_lhs => rw [h1]
    rw [h2, image_image]
    exact image_congr fun z _ => hg z

/-- A map end isotopic to the identity extends over the ball. -/
theorem extendsOverBall_of_isEndIsotopic (h : IsEndIsotopic id A) : ExtendsOverBall A := by
  obtain ⟨Φ, c⟩ := exists_isBallCover h
  exact extendsOverBall_of_isBallCover c fun _ => rfl

/-- An end isotopy between two homeomorphisms gives one from the identity. -/
theorem IsEndIsotopic.symm_comp {F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsEndIsotopic F g) : IsEndIsotopic id (F.symm ∘ g) := by
  obtain ⟨H, hH, hHb, h0, h1, hc⟩ := h
  exact ⟨fun t => F.symm ∘ H t, F.symm.continuous.comp hH, fun t => F.symm.bijective.comp (hHb t),
    funext fun q => by simp [h0], by simp only [h1], fun t e he => by simp [hc t e he]⟩

/-- Torus maps with the same matrix up to sign differ by a translation; in particular the inverse
of a torus map is the torus map of the inverse matrix. -/
theorem IsTorusMap.symm {a b c d : ℤ} (hA : IsTorusMap A a b c d) :
    IsTorusMap A.symm d (-b) (-c) a := by
  have hdet := hA.1
  obtain ⟨k, hk, -, -⟩ := exists_isTorusMap (a := d) (b := -b) (c := -c) (d := a) (by linarith)
  have hAk := hA.comp hk
  rw [show a * d + b * -c = 1 by linarith, show a * -b + b * a = 0 by ring,
    show c * d + d * -c = 0 by ring, show c * -b + d * a = 1 by linarith] at hAk
  have hsq : ∀ q, A (k (A (k q))) = q := by
    obtain ⟨-, s, s', hs, hs', ht⟩ := hAk
    intro q
    obtain ⟨x, rfl⟩ := pillow_surjective q
    have h1 : ∀ y, A (k (pillow y)) = pillow (s * y.1, s' * y.2) := fun y => by
      simpa [torusFun] using ht y
    rw [h1, h1, ← mul_assoc, ← mul_assoc, ← sq, ← sq, hs, hs', one_mul, one_mul]
  have hk' : (A.symm : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) = k ∘ (A ∘ k) :=
    funext fun q => by rw [A.symm_apply_eq]; exact (hsq q).symm
  rw [hk']
  convert hk.comp hAk using 1 <;> ring

/-- The twist of the solid torus along the meridian disc. -/
def meridianTwist (j : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(x.1 : ℂ) * ((x.2 ^ j : Circle) : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, x.2)

/-- The meridian twist commutes with `flip`. -/
theorem flip_meridianTwist (j : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    flip (meridianTwist j x) = meridianTwist j (flip x) :=
  Prod.ext (Subtype.ext (by
    simp only [meridianTwist, flip_fst, flip_snd, map_mul, inv_zpow, Circle.coe_inv_eq_conj])) rfl

/-- Meridian twists compose by adding their exponents. -/
theorem meridianTwist_meridianTwist (i j : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    meridianTwist i (meridianTwist j x) = meridianTwist (j + i) x :=
  Prod.ext (Subtype.ext (by
    simp only [meridianTwist, mul_assoc, ← Circle.coe_mul, zpow_add])) rfl

/-- A meridian twist is bijective. -/
theorem bijective_meridianTwist (j : ℤ) : Bijective (meridianTwist j) := by
  have h0 : ∀ x, meridianTwist 0 x = x := fun x =>
    Prod.ext (Subtype.ext (by simp [meridianTwist])) rfl
  exact ⟨LeftInverse.injective (g := meridianTwist (-j)) fun x => by
      rw [meridianTwist_meridianTwist, add_neg_cancel, h0],
    fun x => ⟨meridianTwist (-j) x, by rw [meridianTwist_meridianTwist, neg_add_cancel, h0]⟩⟩

/-- A ball cover precomposed with a twist along the meridian disc is a ball cover. -/
theorem IsBallCover.comp_meridianTwist
    {Φ : closedBall (0 : ℂ) 1 × Circle → EuclideanSpace ℝ (Fin 3)}
    {h : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (c : IsBallCover Φ h) (j : ℤ) :
    IsBallCover (Φ ∘ meridianTwist j) fun x => h (x.1 * x.2 ^ j, x.2) := by
  have hb := bijective_meridianTwist j
  refine ⟨c.continuous.comp ?_, fun x y => ?_, fun x => c.norm_le _, fun q hq => ?_, fun x => ?_,
    fun a b => ?_, ?_⟩
  · have hz : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => ((x.2 ^ j : Circle) : ℂ) :=
      continuous_subtype_val.comp ((continuous_zpow (G := Circle) j).comp continuous_snd)
    exact (((continuous_subtype_val.comp continuous_fst).mul hz).subtype_mk _).prodMk continuous_snd
  · rw [comp_apply, comp_apply, c.eq_iff, flip_meridianTwist, hb.1.eq_iff, hb.1.eq_iff]
  · obtain ⟨z, hz⟩ := c.exists_eq q hq
    obtain ⟨x, rfl⟩ := hb.2 z
    exact ⟨x, hz⟩
  · rw [comp_apply, c.norm_eq_one_iff]
    simp only [meridianTwist, norm_mul, Circle.norm_coe, mul_one]
  · rw [comp_apply, ← c.apply_boundary]
    exact congrArg Φ (Prod.ext (Subtype.ext (by simp [meridianTwist, boundary])) rfl)
  · rw [image_comp, ← c.image_fixed]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (flip_meridianTwist j y).trans (congrArg _ hy)
    · intro hx
      obtain ⟨y, rfl⟩ := hb.2 x
      exact ⟨y, hb.1 ((flip_meridianTwist j y).symm.trans hx), rfl⟩

/-- The torus map of an upper triangular matrix extends over the ball. -/
theorem extendsOverBall_of_isTorusMap {j : ℤ} (hA : IsTorusMap A 1 j 0 1) : ExtendsOverBall A := by
  obtain ⟨-, s, s', hs, hs', hAx⟩ := hA
  refine extendsOverBall_of_isBallCover ((isBallCover_ballMap_translate hs hs').comp_meridianTwist j)
    fun x => ?_
  rw [hAx]
  simp [torusFun]

end Knot.TwoBridgeCover
