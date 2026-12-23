/-
The generators of one class of the wound family.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundStepped
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelGenerators

/-!
# The generators of one class of the wound family

The generators of the lower circles and the wound family in the class of the least one lie over
generators of the cores, each on the falling or the returning longitude after a number of turns that
the generator of the cores determines.

## Main results

* `RefinedNotions.exists_isTurnFamily`: the generators of the class.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d} {n : ℕ}

/-- Generators of the wound family lie over one generator of the cores. -/
theorem turnTuple_inj {σ σ' : Fin d → Circle} {k k' : ℕ} {b b' : Bool}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ') (hk : k < n) (hk' : k' < n)
    (h : turnTuple F n σ k b = turnTuple F n σ' k' b') : σ = σ' ∧ k = k' ∧ b = b' := by
  cases b <;> cases b'
  · exact (F.fallTuple_inj hσ hσ' hk hk' h).imp_right fun h => ⟨h, rfl⟩
  · exact absurd h (F.fallTuple_ne_returnTuple hσ hσ' hk hk')
  · exact absurd h.symm (F.fallTuple_ne_returnTuple hσ' hσ hk' hk)
  · exact (F.returnTuple_inj hσ hσ' hk hk' h).imp_right fun h => ⟨h, rfl⟩

variable [RiemannSurface S] {X : Type*} {π : X → Gen F.lower (F.wound (bumpShift n))}
  {σ : X → Fin d → Circle} {k : X → ℕ} {b : X → Bool}

/-- The place of a generator of a family is determined by the generator. -/
theorem IsTurnFamily.eq_of_apply_eq (hX : IsTurnFamily π σ k b) {x : X} {σ' : Fin d → Circle}
    {k' : ℕ} {b' : Bool} (hσ' : IsCrossingTuple (range ∘ F.lower) F.core σ') (hk' : k' < n)
    (h : (π x).1 = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (turnTuple F n σ' k' b' j)) : σ x = σ' ∧ k x = k' ∧ b x = b' :=
  turnTuple_inj (hX.isCrossingTuple x) hσ' (Nat.lt_of_succ_lt (hX.lt x)) hk'
    ((isClosedEmbedding_mk_curves (F.isCurveFamily_wound (isShift_bumpShift n))).injective
      ((hX.apply_eq x).symm.trans h))

/-- **The generators of the class** of the least one. -/
theorem exists_isTurnFamily {i₀ : Fin d} {A : C(S, Circle)} {c : Fin d → Circle} (hd : d < n)
    (h : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c) (hπ : Injective π)
    (hX : ∀ x, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n)))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j)) (π x).1)) :
    ∃ σ k b, IsTurnFamily π σ k b := by
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨L, hL⟩ := exists_bandLifts hW
  have h0 : ∀ σ', IsCrossingTuple (range ∘ F.lower) F.core σ' →
      (levelTurns F Hb c σ' = 0 ↔ σ' = c) := fun σ' hσ' => h.levelTurns_eq_zero_iff hL hc hσ'
  have key : ∀ x, ∃ σ', IsCrossingTuple (range ∘ F.lower) F.core σ' ∧ ∃ b : Bool, (π x).1 =
      SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j
        (turnTuple F n σ' (levelTurns F Hb c σ') b j) := fun x => by
    obtain ⟨φ⟩ := hX x
    rw [← (h0 c hc.isCrossingTuple).2 rfl] at φ
    obtain ⟨σ', hσ', τ', hτ', hx⟩ := h.exists_levelTurns_of_whitneyClass hL hc hc.isCrossingTuple
      hd.le (Or.inl rfl) (π x).2 φ
    rcases hτ' with rfl | rfl
    exacts [⟨σ', hσ', false, hx.symm⟩, ⟨σ', hσ', true, hx.symm⟩]
  choose σ hσ b hb using key
  refine ⟨σ, fun x => levelTurns F Hb c (σ x), b, hπ, hσ, fun x =>
    (Nat.succ_le_of_lt (h.levelTurns_lt hL hc (hσ x)).1).trans_lt hd, fun x x' hx hx' => ?_, hb⟩
  rw [(h0 _ (hσ x)).1 hx, (h0 _ (hσ x')).1 hx']

end RefinedNotions

end
