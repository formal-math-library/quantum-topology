/-
The members of a family of ribbon diagrams have the same attachments.
-/
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Ends
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Family

/-!
# The attachments in a family of ribbon diagrams

In a smooth family of ribbon diagrams an end of an arc stays at its place of a coupon. So the
members can be numbered alike.

## Main definitions and results

* `Links5.SurfaceSkein.endPoint_eq_portAt`: an end stays at its place.
* `Links5.SurfaceSkein.steadyMember`: the member at a time with the numbers of another one.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open Canon.SkeinDiagram (IsDiagramFamily)
open Canon.SkeinDiagram.IsDiagramFamily (pieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}
  (hf : IsDiagramFamily T loop edge coupon)
include hf

/-- **In a family an end of an arc stays at its place of a coupon.** -/
theorem endPoint_eq_portAt [T2Space S] {s s' : ℝ} {q : Fin T.graph.numEdges × Fin 2}
    {x : Σ c, (T.graph.label c).Port}
    (h : (pieces T loop edge coupon s).endPoint q = (pieces T loop edge coupon s).portAt x) :
    (pieces T loop edge coupon s').endPoint q = (pieces T loop edge coupon s').portAt x := by
  set A : Fin T.graph.numEdges × Fin 2 → Set ℝ := fun q =>
    {t | (pieces T loop edge coupon t).endPoint q = (pieces T loop edge coupon t).portAt x}
  have hA : ∀ q, IsClosed (A q) := fun q => by
    have h₁ : Continuous fun t => edge q.1 (t, ((q.2 : ℕ) : ℝ)) :=
      (hf.smooth_edge q.1).continuousOn.comp_continuous (Continuous.prodMk_left _) fun _ =>
        ⟨mem_univ _, Canon.arcEnd_mem_Icc q.2⟩
    have h₂ : Continuous fun t => coupon x.1 (t, (T.graph.label x.1).portPoint x.2) :=
      (hf.smooth_coupon x.1).continuous.comp (Continuous.prodMk_left _)
    exact isClosed_eq ((Bundle.contMDiff_proj (n := ∞) (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : S × ℝ → Type _)).continuous.comp h₁) h₂
  have hc : (A q)ᶜ = ⋃ q' ≠ q, A q' := by
    ext t
    obtain ⟨q', hq'⟩ := (hf.isValid t).port_used x
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    constructor
    · intro hq
      exact ⟨q', fun e => hq (e ▸ hq'), hq'⟩
    · rintro ⟨q'', hne, hq''⟩ hq
      exact hne ((hf.isValid t).endPoint_injective (hq''.trans hq.symm))
  have huniv : A q = univ := IsClopen.eq_univ ⟨hA q, isClosed_compl_iff.1
    (hc ▸ (Set.toFinite _).isClosed_biUnion fun q' _ => hA q')⟩ ⟨s, h⟩
  exact eq_univ_iff_forall.1 huniv s'

/-- **The diagram at a time with the numbers of the ends of another one.** -/
def steadyMember [T2Space S] (s₀ s : ℝ) : SkeinDiagram X Y where
  graph :=
    { (hf.member s).graph with
      numEnds := (hf.member s₀).graph.numEnds
      endpoint := (hf.member s₀).graph.endpoint
      end_notMem_coupon := fun i b e h => (hf.isValid s).free_notMem (i, b) fun ⟨x, hx⟩ =>
        (hf.isValid s₀).not_isAttached h ⟨x, endPoint_eq_portAt hf hx⟩
      attached := fun i b c p h => by
        have hp := endPoint_eq_portAt hf ((hf.isValid s₀).endPoint_eq_portAt h) (s' := s)
        obtain ⟨h1, h2, h3⟩ := (hf.isValid s).attached i b c p hp
        exact ⟨h1, h2, hp, h3⟩ }
  free_end i b e h := ((hf.member s).end_free_or_attached i b).elim And.right fun ⟨⟨x, hx⟩, _⟩ =>
    ((hf.isValid s₀).not_isAttached h
      ⟨x, endPoint_eq_portAt hf ((hf.isValid s).endPoint_eq_portAt hx)⟩).elim
  collar := (hf.member s).collar

end Links5.SurfaceSkein

end
