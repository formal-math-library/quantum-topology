import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.GraphLifts

/-!
# Triangles from cartesian injections of the fibres

Let the base changes of a map of prestacks to affines have cartesian injections.  Two edges of the
source over one injective map of algebras, with one target and one image, are sides of a triangle.

## Main results

* `SatakeTheory.CoarseFunctor.exists_simplex_of_strictPullback`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {V X : Prestack k}

/-- **Triangles from cartesian injections of the fibres.** -/
theorem exists_simplex_of_strictPullback (f : V ⟶ X)
    (hf : ∀ x : DiscretePoint X.proj, HasCartesianInjections
      (strictPullback f (pointSlice.toBase X x.pt) (pointSlice.leftFibrations_points _ _)))
    {R T : CommAlgCat.{u} k} {φ : R ⟶ T} (hφ : Function.Injective φ.hom)
    {y y' b : V.points _⦋0⦌} (c : Edge y b) (c' : Edge y' b)
    (hc : V.proj.app _ c.edge = (discreteEdge φ).edge)
    (hc' : V.proj.app _ c'.edge = (discreteEdge φ).edge)
    (h : (Hom.points f).app _ c.edge = (Hom.points f).app _ c'.edge) :
    ∃ t : V.points _⦋2⦌, V.points.δ 0 t = c'.edge ∧ V.points.δ 1 t = c.edge ∧
      V.proj.app _ t = discreteTriangle (𝟙 R) φ := by
  let F := Hom.points f
  have src : ∀ {z : V.points _⦋0⦌} (e : Edge z b), V.proj.app _ e.edge = (discreteEdge φ).edge →
      X.proj.app _ (F.app _ z) = discreteVertex R := fun e he => by
    refine (congrArg (fun q : V.points ⟶ animatedAlgebras k => q.app (op ⦋0⦌) _)
      (Hom.points_proj f)).trans ?_
    rw [← e.src_eq, δ_naturality_apply, he]
    exact (discreteEdge φ).src_eq
  let x : DiscretePoint X.proj := ⟨F.app _ y, R, src c hc⟩
  let σ := Hom.points (pointSlice.toBase X x.pt)
  have hσ : leftFibrations σ := pointSlice.leftFibrations_points X x.pt
  have hx : σ.app _ (pointSlice.identityPoint X x.pt) = x.pt :=
    pointSlice.toBase_identityPoint X x.pt
  obtain ⟨t₁, ω, ht₁, hω⟩ := hσ.exists_edge_lift (pointSlice.identityPoint X x.pt)
    ((c.map F).ofEq hx.symm rfl)
  let W := strictPullback f (pointSlice.toBase X x.pt) hσ
  let E := pullbackSimplex (f := F) (g := σ) c.edge ω.edge hω.symm
  let E' := pullbackSimplex (f := F) (g := σ) c'.edge ω.edge (h.symm.trans hω.symm)
  have hE : (pullback.fst F σ).app _ E = c.edge := fst_pullbackSimplex _ _ _
  have hE' : (pullback.fst F σ).app _ E' = c'.edge := fst_pullbackSimplex _ _ _
  have hω' : (pullback.snd F σ).app _ E' = (pullback.snd F σ).app _ E :=
    (snd_pullbackSimplex _ _ _).trans (snd_pullbackSimplex _ _ _).symm
  have ht : (pullback F σ : SSet.{u + 1}).δ 0 E' = (pullback F σ : SSet.{u + 1}).δ 0 E :=
    pullbackSimplex_ext
      (by rw [δ_naturality_apply, δ_naturality_apply, hE, hE', c.tgt_eq, c'.tgt_eq])
      (by rw [δ_naturality_apply, δ_naturality_apply, hω'])
  obtain ⟨t, ht₀, ht₁, ht⟩ := HasCartesianInjections.exists_simplex (Y := W) (@hf x) hφ
    (Edge.mk E rfl rfl) (Edge.mk E' rfl ht) ((congrArg (V.proj.app _) hE).trans hc)
    ((congrArg (V.proj.app _) hE').trans hc')
  refine ⟨(pullback.fst F σ).app _ t, ?_, ?_, ht⟩
  · exact (δ_naturality_apply (pullback.fst F σ) 0 t).symm.trans ((congrArg _ ht₀).trans hE')
  · exact (δ_naturality_apply (pullback.fst F σ) 1 t).symm.trans ((congrArg _ ht₁).trans hE)

end SatakeTheory.CoarseFunctor

end
