import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.MainEquivalence.RationalPoint

/-!
# Regular rational points

Two rational points of a torsor on a curve that are regular at a place differ by a point of the
group over the ring of the place. A rational point of a reduction to a subgroup has an image in the
torsor.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.map`: images of rational points.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.IsRegularAt.mem_integralPoints`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.AffineTorsor

variable {k H F B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  [CommRing B] [Algebra k B] (Q : AffineTorsor k H B)

/-- Two points of a torsor over the ring of a place differ by a point of the group over it. -/
theorem mem_integralPoints {y : Q.A →ₐ[k] F} {g : Points k H F} {x : Place k F}
    (hy : ∀ a, y a ∈ x.ring) (hg : ∀ a, Q.act y g a ∈ x.ring) : g ∈ integralPoints k H x := by
  let j : x.ring →ₐ[k] F := IsScalarTower.toAlgHom k x.ring F
  let r (y : Q.A →ₐ[k] F) (hy : ∀ a, y a ∈ x.ring) : Q.A →ₐ[k] x.ring :=
    { toRingHom := y.toRingHom.codRestrict x.ring.toSubring hy
      commutes' c := Subtype.ext (y.commutes c) }
  obtain ⟨g', hg', -⟩ := Q.existsUnique_act_eq (r y hy) (r _ hg) fun a =>
    Subtype.ext (Q.act_algebraMap y g a).symm
  refine ⟨g', (Q.existsUnique_act_eq y (Q.act y g) fun a => (Q.act_algebraMap y g a).symm).unique
    ?_ rfl⟩
  exact (Q.comp_act j (r y hy) g').symm.trans (congrArg j.comp hg')

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H L F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [Field F] [Algebra k F] {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- Rational points that are regular at a place differ by an integral point. -/
theorem IsRegularAt.mem_integralPoints {s : T.RationalPoint ψ} {x : Place k F}
    (hs : s.IsRegularAt x) {g : Points k H F} (hg : (s.act g).IsRegularAt x) :
    g ∈ integralPoints k H x := by
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · refine T.P₀.mem_integralPoints (y := s.eval.comp T.ι₀.toAlgHom) (hs.1 hx) fun a => ?_
    rw [← T.ι₀.act_comp]
    exact hg.1 hx a
  · refine T.P₁.mem_integralPoints (y := s.eval.comp T.ι₁.toAlgHom) (hs.2 hx) fun a => ?_
    rw [← T.ι₁.act_comp]
    exact hg.2 hx a

/-- Translates of translates. -/
theorem act_act (s : T.RationalPoint ψ) (g g' : Points k H F) :
    (s.act g).act g' = s.act (g * g') := by
  simp only [act, T.P.act_mul]

variable {π : H →ₐc[k] L} {U : TwoChartTorsor L C k} (r : FamilyAlong π T U) (t : U.RationalPoint ψ)

/-- The image in a torsor of a rational point of a reduction to a subgroup. -/
def map : T.RationalPoint ψ where
  eval := t.eval.comp r.hom.toAlgHom
  eval_algebraMap a := (congrArg t.eval (r.hom.map_algebraMap a)).trans (t.eval_algebraMap a)

/-- Images of translates. -/
theorem map_act (g : Points k L F) : (t.act g).map r = (t.map r).act (Points.comap π g) := by
  simp only [map, act, r.hom.act_comp]

variable {r t}

/-- Images of regular points are regular. -/
theorem IsRegularAt.map {x : Place k F} (ht : t.IsRegularAt x) : (t.map r).IsRegularAt x :=
  ⟨fun hx a => (congrArg (t.eval · ∈ x.ring) (DFunLike.congr_fun r.comm₀ a)).mpr (ht.1 hx _),
    fun hx a => (congrArg (t.eval · ∈ x.ring) (DFunLike.congr_fun r.comm₁ a)).mpr (ht.2 hx _)⟩

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

end
