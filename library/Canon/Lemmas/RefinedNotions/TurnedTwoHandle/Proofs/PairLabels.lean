/-
The pair of handlebodies to which a generator belongs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices

/-!
# The pair of a generator

Two handlebodies with a common boundary make a pair for each `Spin^c` structure on their union. Each
common point of the tori of their circles is a generator for exactly one of these pairs.

## Main results

* `RefinedNotions.exists_gens_eq_labelGenerators`: the generators of a pair.
* `RefinedNotions.exists_mem_pairTuples`: each point is a generator for a pair.
* `RefinedNotions.eq_of_mem_pairTuples`: the pair is unique.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface Bruschlinsky FloerAnalysis.Isotopy
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

/-- The windings of a handlebody in terms of circles on a surface that is read on its boundary. -/
theorem windings_eq_map {V : Body F} {c : CircleFamily E} (h : V.IsReadBy d c) :
    V.windings = (windingSpan (range (range ∘ c))).map
      (pullbackEquiv d.toHomeomorph).dualMap.toLinearMap := by
  obtain ⟨a, ha, hr⟩ := h
  rw [ha.isOfSystem.windings_eq, ← windingSpan_comp]
  exact congrArg (fun r => windingSpan (range r))
    (funext fun i => (hr i).trans (range_comp d _).symm)

/-- **The generators of a pair** between some families of circles are those with one label. -/
theorem exists_gens_eq_labelGenerators {N : ℕ} {c : Fin N → CircleFamily E} (hk : E.k = 1)
    (hd : F.IsReadOn (E.w m) d) (P : BodyPair F) (hc : AreFamilies E c) :
    ∃ κ : H1 E.Surface, ∀ a b, a ≠ b →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (c a) →
      AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (c b) →
        hc.gens (pairTuples d m P) a b = labelGenerators hc.multi m κ a b := by
  obtain ⟨κ, hκ⟩ := P.exists_label
  exact ⟨_, fun a b hab ha hb => congrArg (preimage Subtype.val) (pairTuples_eq hk hd hκ
    (hc.isDiagramFamily a) (hc.isDiagramFamily b) (hc.crosses a b hab) ha hb)⟩

variable {P Q : BodyPair F} {a b : CircleFamily E} (hk : E.k = 1) (ha : IsDiagramFamily E a)
  (hb : IsDiagramFamily E b) (hab : CurveFamily.Crosses a b)
  {x : SymmetricProductSpace E.Surface E.d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include hk ha hb hab hx

/-- **Each common point is a generator** for a pair of the two handlebodies. -/
theorem exists_mem_pairTuples {V X : Body F}
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (hX : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a) :
    ∃ P : BodyPair F, P.lower = V ∧ P.upper = X ∧ x ∈ pairTuples d m P a b := by
  have := E.isOfType.compactSpace
  have : Nonempty E.Surface := ⟨E.w m⟩
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  obtain ⟨κ, hκ⟩ := exists_hasLabel hS (isAttachingFamily_of_isDiagramFamily hk ha m)
    (isAttachingFamily_of_isDiagramFamily hk hb m) hab hx
  refine ⟨⟨V, X, _, hV, hX, (pullbackEquiv d.toHomeomorph).symm κ, rfl⟩, rfl, rfl, _, rfl, ?_⟩
  exact ((pullbackEquiv d.toHomeomorph).apply_symm_apply κ).symm ▸ hκ

/-- **A common point is a generator** for one pair only. -/
theorem eq_of_mem_pairTuples (ha' : P.lower.IsReadBy d a) (hb' : P.upper.IsReadBy d b)
    (hl : Q.lower = P.lower) (hu : Q.upper = P.upper) (h : x ∈ pairTuples d m P a b)
    (h' : x ∈ pairTuples d m Q a b) : Q = P := by
  have := E.isOfType.compactSpace
  have : Nonempty E.Surface := ⟨E.w m⟩
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 :=
    (by have := E.d_add_one; omega : E.genus = E.d) ▸ E.isOfType
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨κ', hκ', h'⟩ := h'
  refine BodyPair.ext hl hu ?_
  rw [hκ, hκ', hl, hu]
  refine Set.ext fun z => and_congr_right fun hz => ?_
  rw [windings_eq_map ha', windings_eq_map hb', ← Submodule.map_inf _
    (pullbackEquiv d.toHomeomorph).dualMap.injective] at hz
  obtain ⟨L, hL, hz⟩ := hz
  have e := h.eqOn hS (isAttachingFamily_of_isDiagramFamily hk ha m)
    (isAttachingFamily_of_isDiagramFamily hk hb m) hab hx h' hL
  rw [← hz]
  exact eq_comm.trans (Eq.congr_right e.symm) |>.trans eq_comm

end RefinedNotions

end
