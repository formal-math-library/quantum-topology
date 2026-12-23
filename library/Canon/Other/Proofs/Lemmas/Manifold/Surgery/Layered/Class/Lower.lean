import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Braid
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Group
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass

/-!
# Twists at a vertex reached by a word

A vertex is reached by a word when it is, up to isotopy, the image of the lowest system under the
word. Twists at such a vertex slide to the lower end, where they become twists about the lowest
system: a twist along one of its curves is absorbed, two meridians reverse a twist and opposite
twists along two meridian curves of one of its discs cancel.

## Main definitions

* `LayerCollar.IsLowerSystem c x₀`: the curves bound discs below, and curves crossing one of them
  once cobound annuli below;
* `CutVertex.IsReached x₀ w x`: the word carries the first system to the second up to isotopy.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F}

namespace SignedBand

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The core of the image of a band is the image of the core. -/
theorem core_map (b : SignedBand F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    (b.map φ).core = b.core.mapDiffeomorph φ :=
  SimpleClosedCurve.ext_toFun rfl

namespace Positive

/-- Every curve in an open set is the core of a positive band of either sign whose twist moves
no point outside the set. -/
theorem exists_of_subset (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ U) (ε : ℤˣ) :
    ∃ b : Positive o, b.1.sign = ε ∧ b.1.core.range = γ.range ∧ ∀ p ∉ U, b.1.twist p = p := by
  obtain ⟨b, hb, hs, hbU, hcore⟩ := exists_isPositive_subset o hU hγ ε
  exact ⟨⟨b, hb⟩, hs, hcore, fun p hp => Band.twist_of_notMem (fun h => hp (hbU h)) _⟩

end Positive

end SignedBand

namespace CutVertex

variable {n : ℕ}

/-- The twists of the word carry the first system to the second up to an isotopy. -/
def IsReached (x₀ : CutVertex n F) (w : List (SignedBand.Positive o)) (x : CutVertex n F) : Prop :=
  (x₀.map (SignedBand.Positive.twists w)).IsIsotopyStep x

variable {x₀ x y : CutVertex n F} {w : List (SignedBand.Positive o)}

/-- The empty word reaches the system. -/
theorem isReached_nil (x₀ : CutVertex n F) : x₀.IsReached ([] : List (SignedBand.Positive o)) x₀ :=
  .of_range_eq (Equiv.refl _) fun i => (range_map_curve _ _ i).trans (image_id _)

/-- A word carrying the reached system on reaches its image. -/
theorem IsReached.append (h : x₀.IsReached w x) {s : List (SignedBand.Positive o)}
    (hs : (x.map (SignedBand.Positive.twists s)).IsIsotopyStep y) : x₀.IsReached (w ++ s) y := by
  refine IsIsotopyStep.trans ?_ ((h.map (SignedBand.Positive.twists s)).trans hs)
  exact .of_range_eq (Equiv.refl _) fun i => by
    simp only [range_map_curve, SignedBand.Positive.image_twists_append, Equiv.refl_apply]

/-- The reached system may be moved by an isotopy. -/
theorem IsReached.trans_isotopyStep (h : x₀.IsReached w x) (hxy : x.IsIsotopyStep y) :
    x₀.IsReached w y :=
  IsIsotopyStep.trans h hxy

end CutVertex

namespace LayerCollar

open SignedBand (Positive)

variable {n : ℕ} {c : LayerCollar F}

/-- The curves of the system bound discs below, and two disjoint curves crossing the same one of
them once and missing the others cobound an annulus below. -/
structure IsLowerSystem (c : LayerCollar F) (x₀ : CutVertex n F) : Prop where
  /-- The curves bound discs below. -/
  boundsDiscBelow : ∀ i, c.BoundsDiscBelow (x₀.curve i)
  /-- Meridian curves of one disc cobound an annulus below. -/
  coboundAnnulusBelow : ∀ (i : Fin n) (p q : SimpleClosedCurve (𝓡 2) F),
    Disjoint p.range q.range → (x₀.curve i).MeetsOnce p → (x₀.curve i).MeetsOnce q →
    (∀ j, j ≠ i → Disjoint (x₀.curve j).range p.range) →
    (∀ j, j ≠ i → Disjoint (x₀.curve j).range q.range) → c.CoboundAnnulusBelow p q

namespace HasTwistMoves

variable (hm : c.HasTwistMoves o)

/-- Twists along disjoint curves commute. -/
theorem letter_commute {a b : Positive o} (h : Disjoint a.1.core.range b.1.core.range) :
    Commute (hm.letter a) (hm.letter b) := by
  obtain ⟨b', hs, hcore, hfix⟩ := Positive.exists_of_subset o
    a.1.core.isCompact_range.isClosed.isOpen_compl (γ := b.1.core) h.subset_compl_left b.1.sign
  rw [← hm.letter_eq_of_range hcore hs]
  show hm.letter a * hm.letter b' = hm.letter b' * hm.letter a
  refine (hm.word_slide a b').trans (congrArg (hm.letter b' * ·) (?_ : hm.letter _ = hm.letter a))
  refine hm.letter_eq_of_range ?_ rfl
  show (a.1.map b'.1.twist).core.range = _
  rw [a.1.range_core_map]
  exact (image_congr fun p hp => hfix p (by simp [hp])).trans (image_id' _)

/-- Twists along curves crossing once satisfy the braid relation. -/
theorem letter_braid [CompactSpace F] {a b : Positive o} (ha : a.1.sign = 1)
    (hb : b.1.sign = 1) (h : a.1.core.MeetsOnce b.1.core) :
    hm.letter a * hm.letter b * hm.letter a = hm.letter b * hm.letter a * hm.letter b := by
  obtain ⟨g, hg, -, him⟩ := a.2.exists_isotopy_image_eq b.2 (ha.trans hb.symm) h isOpen_univ
    (subset_univ _) (subset_univ _) (fun p hp => absurd (mem_univ p) hp)
    (fun p hp => absurd (mem_univ p) hp)
  set a₁ := a.map b.1.twist (b.1.isOrientationPreserving_twist o)
  set a₂ := a₁.map a.1.twist (a.1.isOrientationPreserving_twist o)
  have h1 : hm.letter a * hm.letter b = hm.letter b * hm.letter a₁ := hm.word_slide a b
  have h2 : hm.letter a₁ * hm.letter a = hm.letter a * hm.letter a₂ := hm.word_slide a₁ a
  have h3 : hm.letter a₂ = hm.letter b := hm.letter_eq_of_isotopic hg
    (by rw [show a₂.1.core.range = _ from a₁.1.range_core_map _,
      show a₁.1.core.range = _ from a.1.range_core_map _]; exact him) (ha.trans hb.symm)
  rw [h1, mul_assoc, h2, h3, mul_assoc]

variable {x₀ x : CutVertex n F} {w : List (Positive o)}

/-- A reached system is pulled back to the lowest one, and twists at it slide to the lower end
along the pullback. -/
theorem exists_pullback (hw : x₀.IsReached w x) :
    ∃ (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hψ : IsOrientationPreserving o o ψ) (σ : Equiv.Perm (Fin n)),
      (∀ i, ψ '' (x.curve i).range = (x₀.curve (σ i)).range) ∧
        ∀ a, hm.word w * hm.letter a = hm.letter (a.map ψ hψ) * hm.word w := by
  obtain ⟨h, τ, hh, hx⟩ := hw
  obtain ⟨g, hg, hl, hr⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
  obtain ⟨γ, rfl⟩ := hg.exists_diffeomorph
  have hγo := hg.isCompactlyIsotopicToId.isOrientationPreserving (o := o)
  set φ := Positive.twists w
  have hφo := (Positive.isOrientationPreserving_twists (o := o) w).diffeomorph_symm
  have hψ : IsOrientationPreserving o o (γ.trans φ.symm) := by
    exact hφo.comp hγo (φ.symm.mdifferentiable (by simp)) (γ.mdifferentiable (by simp))
  have hcomp : ∀ S : Set F, γ.trans φ.symm '' S = φ.symm '' (γ '' S) := fun S => by
    rw [image_image]; rfl
  refine ⟨γ.trans φ.symm, hψ, τ.symm, fun i => ?_, fun a => ?_⟩
  · have := hx (τ.symm i)
    rw [CutVertex.range_map_curve, Equiv.apply_symm_apply] at this
    rw [hcomp, ← this, hl.image_image]
    exact φ.toEquiv.symm_image_image _
  · rw [hm.letter_eq_of_isotopic hg.isCompactlyIsotopicToId (a := a) (b := a.map γ hγo)
      (a.1.range_core_map γ).symm rfl]
    refine hm.word_mul_letter w ?_ rfl
    rw [show (a.map (γ.trans φ.symm) hψ).1.core.range = _ from a.1.range_core_map _,
      show (a.map γ hγo).1.core.range = _ from a.1.range_core_map _, hcomp]
    exact φ.toEquiv.image_symm_image _

variable (hx₀ : c.IsLowerSystem x₀)
include hx₀

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A curve with the points of a lowest curve bounds a disc below. -/
theorem boundsDiscBelow_of_range_eq {γ : SimpleClosedCurve (𝓡 2) F} {i : Fin n}
    (h : γ.range = (x₀.curve i).range) : c.BoundsDiscBelow γ := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := hx₀.boundsDiscBelow i
  exact ⟨d, h1, h2, h3, by rw [h4, h], h5⟩

/-- A twist along a curve of a reached system, moved by an isotopy, is absorbed. -/
theorem lowerEquivalent_absorb (hw : x₀.IsReached w x) {a : Positive o} {i : Fin n} {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (ha : h '' (x.curve i).range = a.1.core.range) :
    hm.LowerEquivalent (hm.word w * hm.letter a) (hm.word w) := by
  obtain ⟨ψ, hψ, σ, hx, hmove⟩ := hm.exists_pullback hw
  obtain ⟨g, hg, hl, -⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
  obtain ⟨b, hs, hb, -⟩ := Positive.exists_of_subset o isOpen_univ
    (γ := x.curve i) (subset_univ _) a.1.sign
  have hab : hm.letter a = hm.letter b := hm.letter_eq_of_isotopic hg.isCompactlyIsotopicToId
    (by rw [← ha, hl.image_image, hb]) hs.symm
  rw [hab, hmove b]
  simpa using (hm.lowerEquivalent_of_disc (a := b.map ψ hψ) (boundsDiscBelow_of_range_eq hx₀
    (i := σ i) (by rw [show (b.map ψ hψ).1.core.range = _ from b.1.range_core_map ψ, hb,
      hx]))).mul_right (hm.word w)

/-- Two twists round a curve of a reached system reverse a twist crossing it once. -/
theorem lowerEquivalent_meridians (hw : x₀.IsReached w x) {a e : Positive o} {i : Fin n}
    (ha : a.1.core.range = (x.curve i).range) (hs : a.1.sign = e.1.sign)
    (hae : a.1.core.MeetsOnce e.1.core) :
    hm.LowerEquivalent (hm.word w * (hm.letter e * hm.letter a * hm.letter a))
      (hm.word w * (hm.letter e)⁻¹) := by
  obtain ⟨ψ, hψ, σ, hx, hmove⟩ := hm.exists_pullback hw
  have h := hm.lowerEquivalent_of_meridians (a := a.map ψ hψ) (e := e.map ψ hψ) hs
    (by rw [show (a.map ψ hψ).1.core = _ from a.1.core_map ψ,
      show (e.map ψ hψ).1.core = _ from e.1.core_map ψ]; exact hae.mapDiffeomorph ψ)
    (boundsDiscBelow_of_range_eq hx₀ (i := σ i) (by
      rw [show (a.map ψ hψ).1.core.range = _ from a.1.range_core_map ψ, ha, hx]))
  have e1 : hm.word w * (hm.letter e * hm.letter a * hm.letter a) =
      hm.letter (e.map ψ hψ) * hm.letter (a.map ψ hψ) * hm.letter (a.map ψ hψ) * hm.word w := by
    simp only [← mul_assoc, hmove]
    simp only [mul_assoc, hmove]
  have e2 : hm.word w * (hm.letter e)⁻¹ = (hm.letter (e.map ψ hψ))⁻¹ * hm.word w := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hmove, mul_inv_cancel_right]
  rw [e1, e2]
  exact h.mul_right _

/-- Opposite twists along two disjoint curves crossing one curve of a reached system once and
missing the others cancel. -/
theorem lowerEquivalent_pair (hw : x₀.IsReached w x) {a b : Positive o} {i : Fin n}
    (hs : a.1.sign = b.1.sign) (hd : Disjoint a.1.core.range b.1.core.range)
    (ha : (x.curve i).MeetsOnce a.1.core) (hb : (x.curve i).MeetsOnce b.1.core)
    (ha' : ∀ j, j ≠ i → Disjoint (x.curve j).range a.1.core.range)
    (hb' : ∀ j, j ≠ i → Disjoint (x.curve j).range b.1.core.range) :
    hm.LowerEquivalent (hm.word w * (hm.letter a * (hm.letter b)⁻¹)) (hm.word w) := by
  obtain ⟨ψ, hψ, σ, hx, hmove⟩ := hm.exists_pullback hw
  have hcore : ∀ d : Positive o, (x.curve i).MeetsOnce d.1.core →
      (∀ j, j ≠ i → Disjoint (x.curve j).range d.1.core.range) →
      (x₀.curve (σ i)).MeetsOnce (d.map ψ hψ).1.core ∧
        ∀ j, j ≠ σ i → Disjoint (x₀.curve j).range (d.map ψ hψ).1.core.range := by
    refine fun d h1 h2 => ⟨?_, fun j hj => ?_⟩
    · rw [show (d.map ψ hψ).1.core = _ from d.1.core_map ψ]
      exact (h1.mapDiffeomorph ψ).of_range_eq
        ((SimpleClosedCurve.range_mapDiffeomorph _ _).trans (hx i))
    · rw [show (d.map ψ hψ).1.core.range = _ from d.1.range_core_map ψ, ← σ.apply_symm_apply j,
        ← hx]
      exact disjoint_image_of_injective ψ.injective
        (h2 _ fun h => hj (by rw [← h, σ.apply_symm_apply]))
  have h := hm.lowerEquivalent_of_annulus (a := a.map ψ hψ) (b := b.map ψ hψ) hs
    (hx₀.coboundAnnulusBelow (σ i) _ _ (by
      rw [show (a.map ψ hψ).1.core.range = _ from a.1.range_core_map ψ,
        show (b.map ψ hψ).1.core.range = _ from b.1.range_core_map ψ]
      exact disjoint_image_of_injective ψ.injective hd)
      (hcore a ha ha').1 (hcore b hb hb').1 (hcore a ha ha').2 (hcore b hb hb').2)
  have e1 : hm.word w * (hm.letter a * (hm.letter b)⁻¹) =
      hm.letter (a.map ψ hψ) * (hm.letter (b.map ψ hψ))⁻¹ * hm.word w := by
    rw [← mul_assoc, hmove, mul_assoc, mul_assoc, ← mul_inv_eq_iff_eq_mul.2 (hmove b)]
    group
  rw [e1]
  simpa using h.mul_right (hm.word w)

end HasTwistMoves

end LayerCollar

end Canon
