/-
Families of circles of an exchange of handlebodies with guarded periodic domains.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatTriples
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairLabels

/-!
# Guarded families of circles of an exchange

Let the exchanged circles of two pairs of handlebodies have infinite order in the closed manifold of
the second pair.  Then families of circles of the three handlebodies make an exchange between the
generators of the two pairs when their periodic domains are guarded for the `Spin^c` structures of
the pairs, also when the families are not admissible for the other structures.

## Main definitions

* `RefinedNotions.IsHatGuarded`: guarded families of circles of the three handlebodies.

## Main results

* `RefinedNotions.IsHatGuarded.isExchangeSetting`: they make exchanges.
-/

open CategoryTheory Set Function Filter Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {N n : ℕ}
  {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}

variable (d m P Q χ) in
/-- The families `c` are in general position.  Those with `σ a = 0` are circles of the common first
handlebody of two pairs, the others circles of the second ones, and their periodic domains are
guarded in the hat flavour, for the pairing with `χ`. -/
structure IsHatGuarded (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop where
  /-- The families are in general position. -/
  areFamilies : AreFamilies E c
  /-- The circles of each handlebody. -/
  joined : ∀ a, AreEquivalentFamilies (E.w m) (exchangeSides d m P Q (σ a)) (c a)
  /-- The periodic domains are guarded. -/
  isGuarded : AreGuarded χ m .hat c (σ ⁻¹' {0}) (σ ⁻¹' {0}ᶜ)

namespace IsHatGuarded

variable (hc : IsHatGuarded d m P Q χ c σ)
include hc

/-- Some of the families. -/
theorem comp {e : Fin n → Fin N} (he : e.Injective) (hn : 2 ≤ n) :
    IsHatGuarded d m P Q χ (c ∘ e) (σ ∘ e) where
  areFamilies := hc.areFamilies.comp he hn
  joined a := hc.joined (e a)
  isGuarded := hc.isGuarded.comp IsGuardedFamily.disjoint he (fun _ ha => ha) fun _ ha => ha

/-- The circles of one handlebody. -/
theorem joined_of_mem {i : Fin 3} {a : Fin N} (ha : a ∈ σ ⁻¹' {i}) :
    AreEquivalentFamilies (E.w m) (exchangeSides d m P Q i) (c a) :=
  mem_singleton_iff.1 (mem_preimage.1 ha) ▸ hc.joined a

/-- Two upper families make an admissible diagram. -/
theorem isAdmissible_upper (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0) {a b : Fin N}
    (ha : σ a ≠ 0) (hb : σ b ≠ 0) (hab : a ≠ b) : (hc.areFamilies.pair hab).IsAdmissible :=
  isAdmissible_pair (D := hc.areFamilies.multi) hab fun R hR =>
    hc.isGuarded.eq_zero hk hχ hc.areFamilies (U := σ ⁻¹' {0}ᶜ) subset_union_right
      (.inr IsGuardedFamily.disjoint) R (AddSubgroup.subset_closure ⟨a, ha, b, hb, hab, hR⟩)

end IsHatGuarded

/-- The circles of three handlebodies have good spans when the windings along the exchanged circles
that come from the others are windings along the new ones. -/
theorem hasExchangeSpan_of_windings (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (h : IsUpperExchange P Q)
    (hs : P.upper.windings ⊓ (P.lower.windings ⊔ Q.upper.windings) ≤ Q.upper.windings) :
    HasExchangeSpan (exchangeSides d m P Q 0) (exchangeSides d m P Q 1)
      (exchangeSides d m P Q 2) := by
  have := E.isOfType.compactSpace
  have : Nonempty E.Surface := ⟨E.w m⟩
  have h₀ := bodyCircles_spec hk hd P.exists_lower
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  refine ⟨?_, ?_⟩
  · rw [windings_eq_map h₀.2, windings_eq_map h₁.2, windings_eq_map h₂.2, ← Submodule.map_sup,
      ← Submodule.map_inf _ (LinearEquiv.injective _)] at hs
    exact (Submodule.map_le_map_iff_of_injective (LinearEquiv.injective _) _ _).1 hs
  · obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain rfl : g = E.d := by
      have := hb.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
      have := E.d_add_one
      omega
    have hb' : IsExchangeSystem Q.upper P.upper Q.upper b b' := ⟨hb.left, hb.right, hb.disjoint,
      fun i => (hb.exchange i).imp_right fun h => ⟨hb.right.isOfSystem.2.2.2.2.1 i, h.2⟩⟩
    exact (hb'.hasExchangeSpan hd h₂.2 h₁.2 h₂.2 h₂.1.isSmoothEmbedding h₁.1.isSmoothEmbedding
      h₂.1.isSmoothEmbedding).pure

namespace IsHatGuarded

variable (hc : IsHatGuarded d m P Q χ c σ) (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (h : IsUpperExchange P Q)
  (hs : P.upper.windings ⊓ (P.lower.windings ⊔ Q.upper.windings) ≤ Q.upper.windings)
  (hP : χ ∈ pairPairings d P) (hQ : χ ∈ pairPairings d Q)

include hc in
/-- The circles of one of the pairs have guarded periodic domains. -/
theorem isGuardedSetting {i : Fin 3} (hi : i ≠ 0) : IsGuardedSetting χ m (exchangeSides d m P Q 0)
    (exchangeSides d m P Q i) .hat c (σ ⁻¹' {0}) (σ ⁻¹' {i}) where
  areFamilies := hc.areFamilies
  disjoint := (disjoint_singleton.2 hi.symm).preimage σ
  lower _ ha := hc.joined_of_mem ha
  upper _ ha := hc.joined_of_mem ha
  isGuarded := by
    have := hc.isGuarded.comp (e := id) (T₁ := σ ⁻¹' {0}) (T₁' := σ ⁻¹' {i})
      IsGuardedFamily.disjoint injective_id (fun a ha => ha)
      fun a ha ha' => hi (ha.symm.trans ha')
    exact this

include hc h hP hQ in
/-- The circles of the two pairs are settings of them. -/
theorem isPairSetting : IsPairSetting d m P .hat c (σ ⁻¹' {0}) (σ ⁻¹' {1}) ∧
    IsPairSetting d m Q .hat c (σ ⁻¹' {0}) (σ ⁻¹' {2}) :=
  ⟨⟨χ, hP, hc.isGuardedSetting (i := 1) (by decide)⟩,
    χ, hQ, h.lower_eq ▸ hc.isGuardedSetting (i := 2) (by decide)⟩

include hc hk hd h hs hP hQ

/-- **Guarded families make exchanges** between the generators of the two pairs. -/
theorem isExchangeSetting : IsExchangeSetting hc.areFamilies.multi m .hat (σ ⁻¹' {0}) (σ ⁻¹' {1})
    (σ ⁻¹' {2}) fun a b => {x | x.1 ∈ exchangeTuples d m P Q (σ b) (c a) (c b)} := by
  have hχ : ∀ g, χ (realClass g) = 0 := hP.choose_spec.2.apply_realClass
  have hsp := hasExchangeSpan_of_windings hk hd h hs
  obtain ⟨hp, hq⟩ := hc.isPairSetting h hP hQ
  have hσ : ∀ {i b}, b ∈ σ ⁻¹' {i} → σ b = i := fun h => h
  have fst := ((isSidedClass_isPairSetting hk hd).isSided hp).choose_spec
  have snd := ((isSidedClass_isPairSetting hk hd).isSided hq).choose_spec
  have hd' := IsGuardedFamily.disjoint (o := 0) (σ := σ)
  have hle : σ ⁻¹' {1} ∪ σ ⁻¹' {2} ⊆ σ ⁻¹' {0}ᶜ := by
    rintro a (ha | ha) ha'
    all_goals exact absurd (ha.symm.trans ha') (by decide)
  have hz := hc.isGuarded.eq_zero hk hχ hc.areFamilies (hle.trans subset_union_right)
    (.inr (hd'.mono_right hle))
  have hw := fun {i a} (ha : a ∈ σ ⁻¹' {i}) =>
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (hc.joined_of_mem ha)
  refine ⟨fst.congr fun a ha b hb => ?_, snd.congr fun a ha b hb => ?_, ?_,
    fun a ha b hb b' hb' => ?_, fun b hb b' hb' => ?_, fun a ha b hb => ?_,
    fun hf => absurd hf (by simp [Flavour.hat])⟩
  · simp only [hσ hb]
    rfl
  · simp only [hσ hb]
    rfl
  · exact isSideSetting_of_eq_zero hk
      (fun b hb b' hb' e => absurd (hb.symm.trans (e ▸ hb')) (by decide)) fst.upper snd.upper hz
  · have := hsp.span
    rwa [hw ha, hw hb, hw hb'] at this
  · have := hsp.pure
    rwa [hw hb, hw hb'] at this
  · simp only [hσ hb]
    exact (hc.isGuarded.hasDomainGuard hk hχ hc.areFamilies hd' ha (hle (.inr hb))
      ((isPairedSystem_pairTuples hk hd hQ).pairing hc.areFamilies (snd.ne a ha b hb)
        (h.lower_eq ▸ hc.joined_of_mem ha) (hc.joined_of_mem hb)) (.inr (mem_range_self m))).mono
      (sup_le_sup_left (blockDomains_mono hle) _) subset_rfl subset_rfl

end IsHatGuarded

end RefinedNotions

end
