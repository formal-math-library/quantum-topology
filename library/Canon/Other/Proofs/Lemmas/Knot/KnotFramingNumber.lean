import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy

/-!
# Links with a prescribed framing number

Turning the blackboard fields of a link in general position realises every integer as the framing
number of all components, and an isotopy carries the framed link to every link of the same type.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- A component of a link in general position passes through a point that is no double point of
its own shadow. -/
theorem Link.IsGeneric.exists_simple_parameter {L : Link} (hL : L.IsGeneric)
    (i : Fin L.numComponents) :
    ∃ t₀, ∀ s, L.shadow i s = L.shadow i t₀ → ∃ k : ℤ, s = t₀ + k := by
  obtain ⟨t₀, ht, hnd⟩ : ∃ t ∈ Ico (0 : ℝ) 1, ¬ L.IsDoublePoint (i, t) := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    refine ((hL.finite_doublePoints.preimage (f := fun t : ℝ => (i, t))
      (fun a _ b _ e => (Prod.ext_iff.1 e).2)).subset fun t ht => ?_).not_infinite
        (Ico_infinite zero_lt_one)
    exact ⟨ht, h t ht⟩
  refine ⟨t₀, fun s hs => ?_⟩
  by_contra hk
  refine hnd ⟨(i, Int.fract s), ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_, ?_⟩
  · rintro ⟨-, k, e⟩
    refine hk ⟨-k + ⌊s⌋, ?_⟩
    push_cast
    have := Int.fract_add_floor s
    dsimp only at e
    linarith
  · have := L.shadow_add_int i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at this
    exact this.symm.trans hs

/-- Every integer is the framing number on all components of some framing of a given link. -/
theorem SpatialFramedLink.exists_toLink_eq_framingNumber (K : Link) (n : ℤ) :
    ∃ F : SpatialFramedLink, F.toLink = K ∧ ∀ i, F.framingNumber i = n := by
  obtain ⟨L, hKL, hL⟩ := K.exists_isIsotopic_isGeneric
  have key : ∀ i, ∃ c : ℤ, ∀ k : ℤ, HasPushOffLinking (L.curve i)
      (turnedField (L.curve i) fun t => (k : ℝ) * (2 * Real.pi) * t) (c + k) := fun i => by
    obtain ⟨t₀, ht₀⟩ := hL.exists_simple_parameter i
    exact (Link.isShadowImmersed hL.immersed i).exists_hasPushOffLinking_turned
      (fun s t e => (L.eq_imp i i s t e).2) (t₀ := t₀) fun s e0 e1 =>
        ht₀ s (by simp [Link.shadow, e0, e1])
  choose c hc using key
  let G : SpatialFramedLink := ⟨L, fun i => turnedField (L.curve i)
    fun t => ((n - c i : ℤ) : ℝ) * (2 * Real.pi) * t, fun i =>
    (Link.isShadowImmersed hL.immersed i).isFraming_turnedField (contDiff_const.mul contDiff_id)
      (k := n - c i) fun t => by ring⟩
  have hG : ∀ i, G.framingNumber i = n := fun i => by
    refine G.framingNumber_eq_of_hasPushOffLinking _ ?_
    have h := hc i (n - c i)
    rw [show c i + (n - c i) = n by ring] at h
    exact h
  obtain ⟨F, hF, hGF⟩ := G.exists_isIsotopic_toLink_eq hKL.symm
  obtain ⟨e, he⟩ := hGF.exists_framingNumber_eq
  refine ⟨F, hF, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [he, hG]

end Canon
