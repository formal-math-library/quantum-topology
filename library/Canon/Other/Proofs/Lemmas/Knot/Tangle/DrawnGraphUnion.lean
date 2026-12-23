import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union

/-!
# What unions of graphs and framed links in space cover

The union of two graphs covers what the two cover, and a framed link read as a graph covers its
curves, in the colours of the components and directed along their derivatives.

## Main results

* `Canon.EmbeddedRibbonGraph.drawnStrands_union`, `Canon.EmbeddedRibbonGraph.drawnCoupons_union`
* `Canon.SpatialFramedLink.drawnStrands_toRibbonGraph`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (T S : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

namespace EmbeddedRibbonGraph

/-- The strands of two graphs, as strands of their union. -/
private def unionStrand : T.Strand ⊕ S.Strand ≃ Fin (T.numLoops + S.numLoops) ⊕
    Fin (T.numEdges + S.numEdges) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

private lemma band_union (h : Disjoint T.image S.image) (e : T.Strand ⊕ S.Strand) :
    (T.union S h).band (unionStrand T S e) = Sum.elim T.band S.band e ∧
      (T.union S h).strandColour (unionStrand T S e) = Sum.elim T.strandColour S.strandColour e ∧
      (T.union S h).domain (unionStrand T S e) = Sum.elim T.domain S.domain e := by
  rcases e with (i | i) | (i | i) <;>
    simp only [unionStrand, Equiv.trans_apply, Equiv.sumSumSumComm_apply, Equiv.sumCongr_apply,
      Sum.elim_inl, Sum.elim_inr]
  · exact ⟨Fin.append_left T.loop S.loop i, Fin.append_left T.loopColour S.loopColour i, rfl⟩
  · refine ⟨?_, ?_, rfl⟩
    · exact congrArg (Sum.elim T.edge S.edge) (finSumFinEquiv_symm_apply_castAdd i)
    · exact congrArg (Sum.elim T.edgeColour S.edgeColour) (finSumFinEquiv_symm_apply_castAdd i)
  · exact ⟨Fin.append_right T.loop S.loop i, Fin.append_right T.loopColour S.loopColour i, rfl⟩
  · refine ⟨?_, ?_, rfl⟩
    · exact congrArg (Sum.elim T.edge S.edge) (finSumFinEquiv_symm_apply_natAdd i)
    · exact congrArg (Sum.elim T.edgeColour S.edgeColour) (finSumFinEquiv_symm_apply_natAdd i)

private lemma velocity_union (h : Disjoint T.image S.image) (e : T.Strand ⊕ S.Strand) :
    (T.union S h).curve (unionStrand T S e) = Sum.elim T.curve S.curve e ∧
      (T.union S h).velocity (unionStrand T S e) = Sum.elim T.velocity S.velocity e := by
  obtain ⟨hb, -, hd⟩ := band_union T S h e
  have hc : (T.union S h).curve (unionStrand T S e) = Sum.elim T.curve S.curve e := by
    funext t
    show ((T.union S h).band (unionStrand T S e) t).proj = _
    rw [hb]
    cases e <;> rfl
  refine ⟨hc, funext fun t => ?_⟩
  have key : ∀ (f g : ℝ → EuclideanSpace ℝ (Fin 3)) (D D' : Set ℝ), f = g → D = D' →
      (mfderivWithin 𝓘(ℝ) (𝓡 3) f D t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        mfderivWithin 𝓘(ℝ) (𝓡 3) g D' t (1 : ℝ) := by
    rintro f g D D' rfl rfl
    rfl
  refine (key _ _ _ _ hc hd).trans ?_
  cases e <;> rfl

/-- A union covers what the two graphs cover. -/
theorem drawnStrands_union (h : Disjoint T.image S.image) :
    (T.union S h).drawnStrands = T.drawnStrands ∪ S.drawnStrands := by
  ext q
  constructor
  · rintro ⟨e, t, ht, rfl⟩
    obtain ⟨a, rfl⟩ := (unionStrand T S).surjective e
    obtain ⟨-, hk, hd⟩ := band_union T S h a
    obtain ⟨hc, hv⟩ := velocity_union T S h a
    rw [hd] at ht
    rw [hk, hc, hv]
    rcases a with a | a
    exacts [.inl ⟨a, t, ht, rfl⟩, .inr ⟨a, t, ht, rfl⟩]
  · have key : ∀ a, ∀ t ∈ Sum.elim T.domain S.domain a,
        (Sum.elim T.strandColour S.strandColour a, Sum.elim T.curve S.curve a t,
          directionOf (Sum.elim T.velocity S.velocity a t)) ∈ (T.union S h).drawnStrands :=
      fun a t ht => by
        obtain ⟨-, hk, hd⟩ := band_union T S h a
        obtain ⟨hc, hv⟩ := velocity_union T S h a
        exact ⟨unionStrand T S a, t, hd ▸ ht, by rw [hk, hc, hv]⟩
    rintro (⟨e, t, ht, rfl⟩ | ⟨e, t, ht, rfl⟩)
    exacts [key (.inl e) t ht, key (.inr e) t ht]

/-- A union has the coupons of the two graphs. -/
theorem drawnCoupons_union (h : Disjoint T.image S.image) :
    (T.union S h).drawnCoupons = T.drawnCoupons ∪ S.drawnCoupons := by
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    change Fin (T.numCoupons + S.numCoupons) at c
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective c
    rcases a with a | a
    · refine .inl ⟨a, ?_⟩
      simp [EmbeddedRibbonGraph.union]
    · refine .inr ⟨a, ?_⟩
      simp [EmbeddedRibbonGraph.union]
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨finSumFinEquiv (.inl a), by simp [EmbeddedRibbonGraph.union]⟩
    · exact ⟨finSumFinEquiv (.inr a), by simp [EmbeddedRibbonGraph.union]⟩

/-- A union of two plane framed graphs is plane framed. -/
theorem IsPlaneFramed.union {T S : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : T.IsPlaneFramed) (hS : S.IsPlaneFramed) (h : Disjoint T.image S.image) :
    (T.union S h).IsPlaneFramed := by
  intro e t ht
  obtain ⟨a, rfl⟩ := (unionStrand T S).surjective e
  obtain ⟨hb, -, hd⟩ := band_union T S h a
  obtain ⟨-, hv⟩ := velocity_union T S h a
  rw [hd] at ht
  show ((T.union S h).band (unionStrand T S a) t).2 = _
  rw [hb, hv]
  rcases a with a | a
  exacts [hT a t ht, hS a t ht]

end EmbeddedRibbonGraph

namespace SpatialFramedLink

variable (L : SpatialFramedLink) (c : Fin L.numComponents → κ)

private lemma velocity_toRibbonGraph (i : Fin L.numComponents) (t : ℝ) :
    (L.toFramedLink.toRibbonGraph (Coupon := Coupon) c).1.velocity (.inl i) t =
      deriv (L.curve i) t := by
  show mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => L.curve i u) univ t (1 : ℝ) = _
  rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  rfl

/-- A framed link read as a graph covers its curves. -/
theorem drawnStrands_toRibbonGraph :
    (L.toFramedLink.toRibbonGraph (Coupon := Coupon) c).1.drawnStrands =
      {q | ∃ i t, q = (c i, L.curve i t, directionOf (deriv (L.curve i) t))} := by
  ext q
  constructor
  · rintro ⟨i | i, t, -, rfl⟩
    · exact ⟨i, t, by rw [L.velocity_toRibbonGraph c i t]; rfl⟩
    · exact i.elim0
  · rintro ⟨i, t, rfl⟩
    exact ⟨.inl i, t, mem_univ t, by rw [L.velocity_toRibbonGraph c i t]; rfl⟩

/-- A framed link read as a graph has no coupon. -/
theorem drawnCoupons_toRibbonGraph :
    (L.toFramedLink.toRibbonGraph (Coupon := Coupon) c).1.drawnCoupons = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0

/-- A link framed parallel to the plane is plane framed as a graph. -/
theorem isPlaneFramed_toRibbonGraph
    (h : ∀ i t, L.framing i t = planeFraming (deriv (L.curve i) t)) :
    (L.toFramedLink.toRibbonGraph (Coupon := Coupon) c).1.IsPlaneFramed := by
  rintro (i | i) t -
  · rw [L.velocity_toRibbonGraph c i t]
    exact h i t
  · exact i.elim0

end SpatialFramedLink

end Canon

end
