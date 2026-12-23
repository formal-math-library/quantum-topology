/-
Families of circles of a pure exchange as a setting for signed triangle maps.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.TurnedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ExchangedTops
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureExchange
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureSettings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatPairs
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairLabels

/-!
# Families of circles of pure exchanges

Two pairs of handlebodies have a common first one, and the second ones differ by a pure exchange of
circles.  Admissible families of circles of the three handlebodies are a setting for signed triangle
maps, over every marked surface.  The two upper families have hat tops, which make unique morphisms
of the signed groups of all regular paths, in the hat flavour.

## Main definitions

* `RefinedNotions.ArePureExchanged`: the families.

## Main results

* `RefinedNotions.ArePureExchanged.hasIntegralTop`: the hat tops.
* `RefinedNotions.ArePureExchanged.areTurned`: the morphisms.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality BasedSurface FloerTheory.AbsoluteGrading
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

/-- **The windings along the upper circles** of an exchange have a pure span. -/
theorem isPureIn_exchangeSides {F : BasedSurface} {E : PointedDiagram}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {P Q : BodyPair F} (hk : E.k = 1)
    (hd : F.IsReadOn (E.w m) d) (h : IsUpperExchange P Q) :
    IsPureIn (circleSpan (exchangeSides d m P Q 1) ⊔ circleSpan (exchangeSides d m P Q 2)) := by
  have := E.isOfType.compactSpace
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  obtain ⟨g, b, b', hb⟩ := h.exists_system
  obtain rfl : g = E.d := by
    have := hb.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  have hb' : IsExchangeSystem Q.upper P.upper Q.upper b b' := ⟨hb.left, hb.right, hb.disjoint,
    fun i => (hb.exchange i).imp_right fun h => ⟨hb.right.isOfSystem.2.2.2.2.1 i, h.2⟩⟩
  exact (hb'.hasExchangeSpan hd h₂.2 h₁.2 h₂.2 h₂.1.isSmoothEmbedding h₁.1.isSmoothEmbedding
    h₂.1.isSmoothEmbedding).pure

variable {E : PointedDiagram} {m : Fin E.k} {S S' : TupleSystem E}

/-- `S` and `S'` are the generators of two pairs of handlebodies with a common first one, of which
the second one is a pure exchange of the first.  The families `c` with `σ a = 0` are circles of the
common handlebody, those with `σ a = 1` and with `σ a = 2` are circles of the two others, and their
multi-diagram is admissible. -/
def ArePureExchanged (m : Fin E.k) (S S' : TupleSystem E) {N : ℕ} (c : Fin N → CircleFamily E)
    (σ : Fin N → Fin 3) : Prop :=
  E.k = 1 ∧ ∃ (F : BasedSurface) (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (P Q : BodyPair F),
    F.IsReadOn (E.w m) d ∧ IsPureExchange P Q ∧ S = pairTuples d m P ∧ S' = pairTuples d m Q ∧
      IsAdmissibleFamily m (exchangeSides d m P Q) c σ

namespace ArePureExchanged

variable {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (h : ArePureExchanged m S S' c σ)
  (hf : AreFamilies E c)
include h

omit hf in
/-- Some of the families. -/
theorem comp {n : ℕ} {e : Fin n → Fin N} (he : Function.Injective e) (hn : 2 ≤ n) :
    ArePureExchanged m S S' (c ∘ e) (σ ∘ e) := by
  obtain ⟨hk, F, d, P, Q, hd, hPQ, hS, hS', hc⟩ := h
  exact ⟨hk, F, d, P, Q, hd, hPQ, hS, hS', hc.comp hk he hn⟩

/-- **The families** are a setting for signed triangle maps. -/
theorem isPureSetting : IsPureSetting hf.multi m σ := by
  obtain ⟨hk, F, d, P, Q, hd, hPQ, -, -, hc⟩ := h
  have G := isHatExchange_of_isAdmissibleFamily hk hd hPQ.toIsUpperExchange hc
  have e {a i} (ha : σ a = i) : circleSpan (c a) = circleSpan (exchangeSides d m P Q i) := ha ▸
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (hc.choose_spec.2 a)).symm
  refine ⟨hk, hc.choose_spec.1, fun a b hab => ?_, fun i j l hi hj hl => ?_, fun j l hj hl => ?_⟩
  · obtain h | h | h : σ a = 0 ∨ σ a = 1 ∨ σ a = 2 := by
      generalize σ a = i
      fin_cases i <;> simp
    exacts [G.fst.lower.joined a h b (hab.symm.trans h), G.fst.upper.joined a h b
      (hab.symm.trans h), G.snd.upper.joined a h b (hab.symm.trans h)]
  · have hw := hPQ.isPureIn
    rw [windings_eq_map (bodyCircles_spec hk hd P.exists_lower).2,
      windings_eq_map (bodyCircles_spec hk hd P.exists_upper).2,
      windings_eq_map (bodyCircles_spec hk hd Q.exists_upper).2, ← Submodule.map_sup,
      isPureIn_submoduleOf_map_iff] at hw
    change IsPureIn (Submodule.submoduleOf (circleSpan (exchangeSides d m P Q 0) ⊔
      circleSpan (exchangeSides d m P Q 2)) (circleSpan (exchangeSides d m P Q 1))) at hw
    rwa [← e hi, ← e hj, ← e hl] at hw
  · have hp := isPureIn_exchangeSides hk hd hPQ.toIsUpperExchange
    rwa [← e hj, ← e hl] at hp

/-- **The generators of each pair** are those with one label. -/
theorem exists_labelGenerators_eq : ∃ κ κ' : H1 E.Surface, ∀ a b, σ a = 0 →
    (σ b = 1 → hf.gens S a b = labelGenerators hf.multi m κ a b) ∧
      (σ b = 2 → hf.gens S' a b = labelGenerators hf.multi m κ' a b) := by
  obtain ⟨hk, F, d, P, Q, hd, hPQ, rfl, rfl, hc⟩ := h
  obtain ⟨κ, hκ⟩ := exists_gens_eq_labelGenerators hk hd P hf
  obtain ⟨κ', hκ'⟩ := exists_gens_eq_labelGenerators hk hd Q hf
  have hj {a i} (ha : σ a = i) := ha ▸ hc.choose_spec.2 a
  refine ⟨κ, κ', fun a b ha => ⟨fun hb => hκ a b ?_ (hj ha) (hj hb), fun hb =>
    hκ' a b ?_ (hPQ.lower_eq ▸ hj ha) (hj hb)⟩⟩ <;>
  · rintro rfl
    exact absurd (ha.symm.trans hb) (by decide)

/-- **The generators of the two pairs** are a signed exchange over every marked surface. -/
theorem isSignedExchange (X : MarkedSurface E.Surface) : IsSignedExchange
    (markedMulti hf.multi X) m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) fun a b =>
      markedPoint hf.multi X a b '' hf.gens (![S, S, S'] (σ b)) a b := by
  obtain ⟨κ, κ', hκ⟩ := h.exists_labelGenerators_eq hf
  refine ((h.isPureSetting hf).marked X).isSignedExchange
    (κ := (pullbackEquiv X.map.toHomeomorph).symm κ)
    (κ' := (pullbackEquiv X.map.toHomeomorph).symm κ') (fun a b ha hb => ?_) fun a b ha hb => ?_
  all_goals
    have hab : a ≠ b := by
      rintro rfl
      exact absurd (ha.symm.trans hb) (by decide)
    rw [hb, ← image_markedPoint_labelGenerators (M := hf.multi) m hab X]
  · exact congrArg (image _) ((hκ a b ha).1 hb)
  · exact congrArg (image _) ((hκ a b ha).2 hb)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The upper circles** have integral tops. -/
theorem hasIntegralTop {j l : Fin N} (hj : σ j = 1) (hl : σ l = 2) (hjl : j ≠ l) :
    HasIntegralTop (hf.multi.pair j l hjl) m := by
  obtain ⟨hk, F, d, P, Q, hd, hPQ, -, -, hc⟩ := h
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  have hj' := hc.choose_spec.2 j
  have hl' := hc.choose_spec.2 l
  rw [hj] at hj'
  rw [hl] at hl'
  obtain ⟨g, x, y, hxy⟩ := hPQ.exists_system
  exact hxy.holds_of_isAdmissible isKeptByHandles_hasIntegralTop
    isKeptByChanges_hasIntegralTop (E := hf.multi.pair j l hjl) hk hd h₁.2 h₂.2
      h₁.1.isSmoothEmbedding h₂.1.isSmoothEmbedding hj' hl' (hc.choose_spec.1.pair hjl)

end ArePureExchanged

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The morphisms of hat tops** of one family of each handlebody, over every marked surface. -/
theorem ArePureExchanged.hasChangedHoms {c : Fin 3 → CircleFamily E}
    (h : ArePureExchanged m S S' c id) (hf : AreFamilies E c) (W : C(E.Surface, Circle))
    (X : MarkedSurface E.Surface)
    {h01 : (0 : Fin 3) ≠ 1} {h12 : (1 : Fin 3) ≠ 2} {h02 : (0 : Fin 3) ≠ 2} :
    HasChangedHoms (D := markedMulti hf.multi X) (sideTwist (M := hf.multi) W {0} X) m h01 h12 h02
      (markedPoint hf.multi X 0 1 '' hf.gens S 0 1)
      (markedPoint hf.multi X 0 2 '' hf.gens S' 0 2) := by
  obtain ⟨κ, κ', hκ⟩ := h.exists_labelGenerators_eq hf
  have H := h.isPureSetting hf
  refine hasChangedHoms_of_hasTranslate ?_ ((h.isSignedExchange hf X).corner 0 rfl 1 rfl 2 rfl)
    (fun Δ => ?_) fun Δ _ hQ => ?_
  · rintro _ ha ⟨_, rfl, rfl⟩
    exact ha rfl
  · change HasTranslate m Δ (_ '' hf.gens S 0 1) (_ '' hf.gens S' 0 2)
    rw [(hκ 0 1 rfl).1 rfl, (hκ 0 2 rfl).2 rfl,
      image_markedPoint_labelGenerators (M := hf.multi) m h01 X,
      image_markedPoint_labelGenerators (M := hf.multi) m h02 X]
    exact (H.marked X).hasTranslate _ _ Δ
  · exact (h.hasIntegralTop hf rfl rfl h12).hasHatTop_sideRule H.one
      (isDiscSetting_torsionGenerators H.one H.admissible m h12 .hat) W (by simp) hQ

/-- **The families of a pure exchange** have unique morphisms of hat tops. -/
theorem ArePureExchanged.areTurned {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}
    (h : ArePureExchanged m S S' c σ) (W : C(E.Surface, Circle)) : AreTurned W m S S' c σ := by
  obtain ⟨-, _, _, _, _, -, -, -, -, hf, -⟩ := id h
  refine .of_triples (h.isSignedExchange hf) fun e hf he hσ X => ?_
  have h₃ := h.comp he (by norm_num)
  rw [hσ] at h₃
  exact h₃.hasChangedHoms hf W X

end RefinedNotions
