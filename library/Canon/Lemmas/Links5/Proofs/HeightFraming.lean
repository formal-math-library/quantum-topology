/-
The classes of framed heights agree with those of marked tangles.
-/
import Canon.Lemmas.Links5.Proofs.HeightFraming.Classes
import Canon.Lemmas.Links5.Proofs.HeightFraming.Shrink
import Canon.Published5.BordFF
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators

/-!
# Framed heights and marked tangles

A tangle whose height is a framed function has framing vectors at the critical points of the
height.  In the proofs it is replaced by a marked tangle.  This has covectors and an inner product
at all of its points, and the condition that at a critical point the covectors, in a frame which is
orthonormal for the inner product, frame the height.  So marks contain choices that a framing of the
height does not have: the marks away from the critical points, and the inner products.

Both have a filtration by the index of the critical points, and more generally parts given by
classes of critical points.  Over a family of tangles with framings of the height and with marks the
parts agree: a framed height is of a class exactly if the marks are of the same class.

## Main results

* `Links5.HeightFraming.isMarkedAt_classCondition_iff`: the classes agree, for a member of a family.
* `Links5.HeightFraming.isMarkedAt_filtrationCondition_iff`: the steps of the filtrations agree.
* `Links5.HeightFraming.mem_markedPart_iff`: the steps in the spaces of tangles agree.
-/

open CategoryTheory Set Filter Topology Module Function CobordismGeneral Manifold HigherBord
open HigherTangle
open Canon.Bordism (prependTimesEquiv)
open TangleGeneral.Continuous
open TangleGeneral.Higher
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open scoped Manifold ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Links5.HeightFraming

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {A B : Set ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

/-- Every point of a marked tangle has a frame which is orthonormal for its mark, with a chart. -/
theorem exists_isFrameChart (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) K l) {s : ExtSimplex l}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (simplexMembers σ s).base.union)
    (g : InnerProduct (k + (n + 1))) :
    ∃ f c, IsOrthoFrame g f ∧
      IsFrameChart (prependTimesEquiv k (n + 1) '' (simplexMembers σ s).base.union)
        (prependTimesEquiv k (n + 1) e) f c := by
  have hU : ∀ (e : Canon.Bordism.Ambient (k + (n + 1))), e ∈ (simplexMembers σ s).base.union ↔
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.M := fun e => by
    refine mem_union_stableTuple.trans (and_congr_right fun _ => iff_of_eq ?_)
    exact congrArg (fun a : Fin 0 → ℝ => ((a, e.2, s) : Total 0 (k + (n + 1)) l) ∈ σ.M)
      (Subsingleton.elim _ 0)
  obtain ⟨e₀, y⟩ := e
  obtain ⟨rfl, hx⟩ := (hU _).1 he
  let x : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), y, s)
  obtain ⟨f, hf, hfi, hfW⟩ := exists_isOrthoFrame g (finrank_verticalCoords σ.toPBordSimplex hx)
  have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x := fun i => by
    obtain ⟨p, hp, hpi⟩ := hfW i
    rwa [← show p = ((0 : Fin 0 → ℝ), coordVector (f i)) from
      Prod.ext (Subsingleton.elim _ _) hpi]
  let V := verticalSpace σ.M x
  obtain ⟨q₀, hq₀⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have hid : q₀.toContinuousLinearMap.toLinearMap.domRestrict V = LinearMap.id :=
    LinearMap.ext fun v => DFunLike.congr_fun hq₀ v
  obtain ⟨δ, ε, g', hg⟩ := exists_isSheetChart σ.toPBordSimplex hx q₀.toContinuousLinearMap
    (hid ▸ Function.bijective_id)
  exact ⟨f, _, hf, hg.isFrameChart (σ.toPBordSimplex.finrank_verticalSpace hx)
    (fun y hy => (hU (0, y)).2 ⟨rfl, hy⟩) hfi hvert⟩

/-- **The classes agree**: if the marks of a tangle frame the height, they are of a class of data
exactly if a framed function which is the height is of the class of functions. -/
theorem isMarkedAt_classCondition_iff (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) K l) (s : ExtSimplex l)
    (F : Published5.FramedFunctionOn (n + 1) (fibre σ.M s))
    (hF : ∀ b, F.toFun b = b.1 (Sum.inr (Fin.last (k + n))))
    (htop : IsMarkedAt (filtrationCondition k n (n + 2)) (simplexMembers σ s)) :
    IsMarkedAt (classCondition k (dataClass A B) (isScaleInvariant_dataClass A B))
      (simplexMembers σ s) ↔ F.IsOfClass {G | ∀ x, IsOfType A B G.toFun x} := by
  have hU : ∀ e ∈ (simplexMembers σ s).base.union, toEuclid _ e ∈ fibre σ.M s := fun e he =>
    (mem_union_stableTuple.1 he).2
  have htop' : IsMarkedAt (classCondition k (dataClass univ univ)
      (isScaleInvariant_dataClass univ univ)) (simplexMembers σ s) := fun e z hz =>
    (htop e z hz).mono fun J hJ => ((isInFiltration_iff _ J).1 hJ).imp
      (fun ⟨i, _, h⟩ => ⟨i, trivial, h⟩) fun ⟨i, _, h⟩ => ⟨i, trivial, h⟩
  constructor
  · intro hm b
    obtain ⟨φ, G, h⟩ := F.exists_framedFunction b
    obtain ⟨Φ, hΦ, hc, hx⟩ := exists_isFramedCoordinateSystem h
    refine ⟨φ ∘ Φ, G.comap Φ hΦ, fun x hreg => ?_, hc⟩
    obtain rfl := hx x hreg
    let e : Canon.Bordism.Ambient (k + (n + 1)) := ofEuclid _ b
    have heb : toEuclid _ e = b := toEuclid_ofEuclid _
    have he : e ∈ (simplexMembers σ s).base.union := mem_union_stableTuple.2
      ⟨funext fun j => by simp [e, ofEuclid, Canon.Bordism.inclLinear], heb ▸ b.2⟩
    have hz := label_simplexMembers_of_mem σ he
    exact (hasFrameData_iff hU heb hF hc (exists_isFrameChart σ he _) (htop' e _ hz)).1
      (hm e _ hz) hreg
  · intro h e z hz
    have he : e ∈ (simplexMembers σ s).base.union := by
      by_contra he
      simp [label_simplexMembers_of_notMem σ he] at hz
    obtain ⟨φ, G, hG, hc⟩ := h ⟨_, hU e he⟩
    exact (hasFrameData_iff hU rfl hF hc (exists_isFrameChart σ he _) (htop' e z hz)).2 (hG 0)

/-- Typical functions are those of a class. -/
theorem isKTypical_iff {m : ℕ} (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))) (j : ℕ) :
    G.IsKTypical ((j : ℤ) - 1) ↔ ∀ x, IsOfType {i | i < j} {i | i + 1 < j} G.toFun x := by
  refine forall₂_congr fun x _ => or_congr (and_congr_right fun _ => ?_) (exists_congr fun i =>
    and_congr_left fun _ => ?_)
  · rw [mem_ofPred_eq]
    omega
  · rw [mem_ofPred_eq]
    omega

/-- **The steps of the filtrations agree**: if the marks of a tangle frame the height, they are of
the step `j` exactly if a framed function on the tangle which is the height is `(j-1)`-typical. -/
theorem isMarkedAt_filtrationCondition_iff (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) K l) (s : ExtSimplex l)
    (F : Published5.BordFramedFunction σ.toPBordSimplex s)
    (hF : ∀ b, F.toFun b = Published5.height b.1)
    (htop : IsMarkedAt (filtrationCondition k n (n + 2)) (simplexMembers σ s)) (j : ℕ) :
    IsMarkedAt (filtrationCondition k n j) (simplexMembers σ s) ↔ F.IsTypical ((j : ℤ) - 1) := by
  unfold Published5.BordFramedFunction.IsTypical
  simp only [isKTypical_iff]
  rw [← isMarkedAt_classCondition_iff σ s F.toFramedFunctionOn hF htop]
  refine forall₃_congr fun e z _ => ?_
  exact ⟨fun hd => hd.mono fun J => (isInFiltration_iff j J).1,
    fun hd => hd.mono fun J => (isInFiltration_iff j J).2⟩

/-- **The steps in the spaces of tangles agree**: for a family of tangles whose marks frame the
height, the marks lie in the step `j` exactly if framed functions on the tangles which are the
heights are `(j-1)`-typical. -/
theorem mem_markedPart_iff {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (τ : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj d).obj L)
    (β : ((Published5.FramedBordV 0 (n + 1) (k + n) univ).obj d).obj L)
    (h : β.toPBordSimplex = τ.toPBordSimplex)
    (hβ : ∀ s b, (β.framedFunction s).toFun b = Published5.height b.1)
    (htop : (markedPart k n (n + 2)).Mem τ) (j : ℕ) :
    (markedPart k n j).Mem τ ↔
      β ∈ range (((Published5.FramedBordV.ofSubset 0 (k + n)
        (subset_univ {G | G.IsKTypical ((j : ℤ) - 1)})).app d).app L) := by
  obtain ⟨σ, F, hc, hF, hK⟩ := β
  obtain rfl : σ = τ.toPBordSimplex := h
  refine (forall_congr' fun s => isMarkedAt_filtrationCondition_iff (π := baseMap 0 k (n + 1)) τ s
    (F s) (hβ s) (htop s) j).trans ⟨fun h => ⟨⟨_, F, hc, hF, h⟩, rfl⟩, ?_⟩
  rintro ⟨⟨σ, F', hc', hF', h⟩, h1⟩
  cases h1
  exact h

end Links5.HeightFraming
