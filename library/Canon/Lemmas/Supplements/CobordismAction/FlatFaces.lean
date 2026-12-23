import Canon.Lemmas.Supplements.CobordismAction.FlatTuple
import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Equal and joined tuples of flat bordisms

A tuple of flat bordisms with pictures depends only on the points with times in the box, and its
picture is empty when none of them is on a strand.  Data with one parameter are a path between
tuples.

## Main results

* `Supplements.FlatTuple.toTuple_congr_of_mem`, `Supplements.FlatTuple.toTuple_congr`: data with
  the same points over the box.
* `Supplements.FlatTuple.toTuple_eq_empty`: the empty picture.
* `Supplements.FlatTuple.π₀_mk_eq`: the ends of a path are in one component.
-/

open scoped Simplicial
open CategoryTheory Opposite HigherBord HigherFusion

noncomputable section

namespace Supplements

/-- The derivatives in the directions of the first factor agree when the maps agree along it. -/
theorem fderiv_congr_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E × F → G} {u : E} {s : F} (hf : DifferentiableAt ℝ f (u, s))
    (hg : DifferentiableAt ℝ g (u, s)) (h : ∀ u, f (u, s) = g (u, s)) {v : E} :
    fderiv ℝ f (u, s) (v, 0) = fderiv ℝ g (u, s) (v, 0) := by
  have h₁ := hf.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)
  have h₂ := hg.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)
  have h₃ : f ∘ (fun u => (u, s)) = g ∘ fun u => (u, s) := funext h
  rw [h₃] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) v

namespace FlatTuple

variable {J : Cell} {m l r : ℕ} {k : Fin 3 → ℕ}

/-- If no point over the box is on a strand, then the picture is empty. -/
theorem toTuple_eq_empty (X : FlatTuple J m k l r)
    (h : ∀ q ∈ timeDomain X.I X.time (⋃ β, X.part β), q ∉ X.tube) :
    X.toTuple = PictureTuple.empty J X.op X.toTuple.1.2.1 := by
  refine PictureTuple.ext rfl rfl (funext fun β => Set.eq_empty_of_forall_notMem ?_)
  rintro _ ⟨q, ⟨hq, hU⟩, rfl⟩
  exact h q (timeDomain_mono (Set.subset_iUnion _ β) hq) hU

/-- Data whose times and positions agree over the simplex give the same tuple when their parts have
the same points over the box and the same of these are on strands, with the same picture. -/
theorem toTuple_congr_of_mem {X Y : FlatTuple J m k l r} (hop : X.op = Y.op) (hI : X.I = Y.I)
    (htime : ∀ u, ∀ s : ExtSimplex l, X.time (u, s.1) = Y.time (u, s.1))
    (hplace : ∀ u, ∀ s : ExtSimplex l, X.place (u, s.1) = Y.place (u, s.1))
    (hpart : ∀ β, timeDomain X.I X.time (X.part β) = timeDomain X.I X.time (Y.part β))
    (htube : ∀ β, ∀ q ∈ timeDomain X.I X.time (X.part β), q ∈ X.tube ↔ q ∈ Y.tube)
    (hcoord : ∀ β, ∀ q ∈ timeDomain X.I X.time (X.part β) ∩ X.tube,
      coordinateMap X.coord (q.1, q.2.1) = coordinateMap Y.coord (q.1, q.2.1) ∧
        coordinateSlope X.coord (q.1, q.2.1) = coordinateSlope Y.coord (q.1, q.2.1)) :
    X.toTuple = Y.toTuple := by
  have hdom : ∀ D, timeDomain X.I X.time D = timeDomain Y.I Y.time D := fun D => by
    rw [timeDomain, timeDomain, hI]
    refine Set.ext fun q => and_congr_right' ?_
    rw [flatTime, flatTime, htime]
  have hτ := X.isTimeMap.smooth.differentiable (by simp)
  have hτ' := Y.isTimeMap.smooth.differentiable (by simp)
  have hp := X.isPositionMap.smooth.differentiable (by simp)
  have hp' := Y.isPositionMap.smooth.differentiable (by simp)
  refine PictureTuple.ext hop (Subtype.ext (Prod.ext hI (funext fun β => ?_)))
    (funext fun β => ?_)
  · refine (StrSimplex.graphInf_flat (X.isTimeMap_part β) (X.isPositionMap_part β)).trans
      (Eq.trans ?_ (StrSimplex.graphInf_flat (Y.isTimeMap_part β) (Y.isPositionMap_part β)).symm)
    have h : ∀ q v, flatPoint X.time X.place q v = flatPoint Y.time Y.place q v := fun q v => by
      rw [flatPoint, flatPoint, flatTime, flatTime, htime, hplace,
        fderiv_congr_fst (hp _) (hp' _) fun u => hplace u q.2,
        fderiv_congr_fst (hτ _) (hτ' _) fun u => htime u q.2]
    rw [hpart, hdom]
    simp only [h]
  · change straightPoint X.time X.place X.coord '' (timeDomain X.I X.time (X.part β) ∩ X.tube) =
      straightPoint Y.time Y.place Y.coord '' (timeDomain Y.I Y.time (Y.part β) ∩ Y.tube)
    have h : timeDomain X.I X.time (X.part β) ∩ X.tube =
        timeDomain Y.I Y.time (Y.part β) ∩ Y.tube := by
      rw [← hdom, ← hpart]
      exact Set.ext fun q => and_congr_right (htube β q)
    rw [← h]
    refine Set.image_congr fun q hq => ?_
    obtain ⟨h₁, h₂⟩ := hcoord β q hq
    simp only [straightPoint, flatPlace, flatTime, htime, hplace, h₁, h₂]

/-- Data that agree over the simplex, up to the parts and the strands, give the same tuple when
their parts have the same points over the box and the same of these are on strands. -/
theorem toTuple_congr {X Y : FlatTuple J m k l r} (hop : X.op = Y.op) (hI : X.I = Y.I)
    (htime : ∀ u, ∀ s : ExtSimplex l, X.time (u, s.1) = Y.time (u, s.1))
    (hplace : ∀ u, ∀ s : ExtSimplex l, X.place (u, s.1) = Y.place (u, s.1))
    (hcoord : ∀ i t, ∀ s : ExtSimplex l, X.coord i (t, s.1) = Y.coord i (t, s.1))
    (hpart : ∀ β, timeDomain X.I X.time (X.part β) = timeDomain X.I X.time (Y.part β))
    (htube : ∀ β, ∀ q ∈ timeDomain X.I X.time (X.part β), q ∈ X.tube ↔ q ∈ Y.tube) :
    X.toTuple = Y.toTuple :=
  have hφ := fun i => (X.isStraightPicture.smooth i).differentiable (by simp)
  have hφ' := fun i => (Y.isStraightPicture.smooth i).differentiable (by simp)
  toTuple_congr_of_mem hop hI htime hplace hpart htube fun _ q _ =>
    ⟨funext fun i => hcoord i _ q.2, funext fun i =>
      fderiv_congr_fst (hφ i _) (hφ' i _) fun t => hcoord i t q.2⟩

/-- The ends of a path of tuples are in one component. -/
theorem π₀_mk_eq {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (X : FlatTuple J m (fun i => (K.unop i).len) 1 r) :
    SSet.π₀.mk (X := (pictureTuples J m).obj K)
        (X.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom).toTuple =
      SSet.π₀.mk (X := (pictureTuples J m).obj K)
        (X.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom).toTuple :=
  SSet.π₀.sound (SSet.Edge.mk (X := (pictureTuples J m).obj K) X.toTuple
    (X.toTuple_spatial _).symm (X.toTuple_spatial _).symm)

end FlatTuple

end Supplements
