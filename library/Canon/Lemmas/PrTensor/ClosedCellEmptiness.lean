/-
The closed cell of an empty framed manifold has no morphism to or from that of a non-empty one.
-/
import Canon.Lemmas.Bordism.Higher.ClosedVertexEmptiness
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CellTriangles
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Morphisms between closed cells of framed manifolds

In the homotopy category of the closed cells of the framed bordisms a morphism is a string of
arrows, each joined by paths to its two ends. The arrows run in the constant direction, so their
two faces have the same points, and being empty is constant along paths. So a morphism joins
closed manifolds that are both empty or both not empty.

## Main results

* `PrTensor.FramedBordism.isEmpty_iff_of_hom`: the statement.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped Manifold ContDiff

namespace HigherCat.NUpleSimplicialSpace

/-- The map between the indices `(1, …, 1, K)` fixes the entries `1`. -/
theorem loopIndexMap_apply_of_lt :
    ∀ (k : ℕ) {n : ℕ} {K K' : Fin n → SimplexCategory} (f : K ⟶ K') (i : Fin (n + k)),
      (i : ℕ) < k → ∀ a, (((loopIndexMap k f i).toOrderHom a : Fin _) : ℕ) = (a : ℕ)
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, _, _, ⟨0, _⟩, _ => fun _ => rfl
  | k + 1, _, _, _, f, ⟨v + 1, hv⟩, hi =>
      loopIndexMap_apply_of_lt k f ⟨v, Nat.lt_of_succ_lt_succ hv⟩ (Nat.lt_of_succ_lt_succ hi)

end HigherCat.NUpleSimplicialSpace

namespace HigherBord.extendedFrGamma

variable {n : ℕ}

/-- A map of the last index leaves the points of a bordism as they are. -/
theorem graph_map_loopIndexMap {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K') {m : SegalGamma}
    {L : SimplexCategoryᵒᵖ}
    (p : (((extendedFrGamma.{w} n).obj m).obj (op (loopIndex n K'))).obj L) (β : Fin m) :
    ((((extendedFrGamma.{w} n).obj m).map (loopIndexMap n f).op).app L p).down.1.2 β =
      p.down.1.2 β := by
  obtain ⟨r, hr⟩ := p.down.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  refine Set.inter_eq_left.2 fun z hz i => ?_
  obtain ⟨q, rfl⟩ := hG.symm.subset hz
  have hs := σ.subset_box q.1.1 q.2.1 i
  rw [hI] at hs
  refine ⟨lt_of_eq_of_lt (congrArg (fun c => (p.down.1.1 i).a c _)
      (Fin.ext (b := 0) (loopIndexMap_apply_of_lt n f (loopDir i) i.isLt 0))) hs.1,
    lt_of_lt_of_eq hs.2 (congrArg (fun c => (p.down.1.1 i).b c _) (Fin.ext ?_)).symm⟩
  refine (loopIndexMap_apply_of_lt n f (loopDir i) i.isLt _).trans ?_
  exact (len_loopIndex_of_lt n K _ i.isLt).trans (len_loopIndex_of_lt n K' _ i.isLt).symm

/-- A bordism without points has empty boundary. -/
theorem hasEmptyBoundary_of_graph_eq_empty {M : (Fin (1 + n) → SimplexCategory)ᵒᵖ}
    {m : SegalGamma} {L : SimplexCategoryᵒᵖ}
    (p : (((extendedFrGamma.{w} n).obj m).obj M).obj L) (h : ∀ β, p.down.1.2 β = ∅) :
    HasEmptyBoundary n (extendedFrGamma.{w} n) m M L p :=
  (hasEmptyBoundary_iff p).2 fun _ _ β z hz => absurd ((h β).subset hz) (Set.notMem_empty z)

/-- The bordism under a closed cell of framed bordisms has no points. -/
def IsEmptyCell (x : (closedCells n (n := 1) (extendedFrGamma.{w} n)).Obj) : Prop :=
  (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1)).app (op ⦋0⦌) x).down).1.2
    (0 : Fin 1) = ∅

/-- The bordism of a closed cell, read at an index, has no points exactly when the cell has. -/
theorem graph_toCell_map_toZero (x : (closedCells n (n := 1) (extendedFrGamma.{w} n)).Obj)
    (K : Fin 1 → SimplexCategory) :
    (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K).app (op ⦋0⦌)
      (((closedCells n (n := 1) (extendedFrGamma.{w} n)).map (toZero K).op).app (op ⦋0⦌)
        x)).down).1.2 (0 : Fin 1) =
    (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1)).app (op ⦋0⦌)
      x).down).1.2 (0 : Fin 1) :=
  (congrArg (fun q => (ULift.down q).1.2 (0 : Fin 1))
    (congrArg (fun t => t.app (op ⦋0⦌) x)
      (BraidedDualizability.FFT.relLooping_toCell_naturality n
        ((extendedFrGamma.{w} n).map (SegalGamma.unitHom (1 : ℕ))) (toZero K)))).trans
    (graph_map_loopIndexMap (toZero K) _ 0)

/-- Paths of closed cells keep emptiness. -/
theorem graph_toCell_eq_empty_of_π₀_mk_eq {K : Fin 1 → SimplexCategory}
    {a b : ((closedCells n (n := 1) (extendedFrGamma.{w} n)).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b)
    (ha : (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K).app (op ⦋0⦌) a).down).1.2
      (0 : Fin 1) = ∅) :
    (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K).app (op ⦋0⦌) b).down).1.2
      (0 : Fin 1) = ∅ := by
  have h' := congrArg
    (SSet.mapπ₀ (closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact ((hasEmptyBoundary_and_graph_eq_empty_iff h' (0 : Fin 1)).1
    ⟨hasEmptyBoundary_of_graph_eq_empty _ fun β => by
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ha, ha⟩).2

/-- An arrow of closed cells joins two empty or two non-empty ones. -/
theorem isEmptyCell_iff_of_arrow {x y : (closedCells n (n := 1) (extendedFrGamma.{w} n)).Obj}
    (t : ((closedCells n (n := 1) (extendedFrGamma.{w} n)).homSpace x y).Obj) :
    IsEmptyCell x ↔ IsEmptyCell y := by
  let X := closedCells n (n := 1) (extendedFrGamma.{w} n)
  let K₀ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  let K₁ : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)
  let d : Fin 2 → (K₀ ⟶ K₁) := fun i =>
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))
  let w₁ : (X.obj (op K₁)) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have key := hoPullback.π₀_mk_app_fst_eq _ _ t
  have econst : ∀ {A Y : SSet.{w}} (y : Y _⦋0⦌) (a : A _⦋0⦌),
      (SSet.const y : A ⟶ Y).app (op ⦋0⦌) a = y := fun {A Y} y a => by
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    show Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [h]
    simp
  have efst : ∀ {W : NUpleSimplicialSpace.{w} 0} (a b : W ⟶ X.curry _⦋0⦌)
      (z : (W.obj (op (zeroIndex 0))) _⦋0⦌),
      (fst (X.obj (op K₀)) (X.obj (op K₀))).app (op ⦋0⦌)
        (((lift a b).app (op (zeroIndex 0))).app (op ⦋0⦌) z) =
          (a.app (op (zeroIndex 0))).app (op ⦋0⦌) z := fun a b z =>
    congrArg (fun s => (s.app (op (zeroIndex 0))).app (op ⦋0⦌) z) (lift_fst a b)
  have esnd : ∀ {W : NUpleSimplicialSpace.{w} 0} (a b : W ⟶ X.curry _⦋0⦌)
      (z : (W.obj (op (zeroIndex 0))) _⦋0⦌),
      (snd (X.obj (op K₀)) (X.obj (op K₀))).app (op ⦋0⦌)
        (((lift a b).app (op (zeroIndex 0))).app (op ⦋0⦌) z) =
          (b.app (op (zeroIndex 0))).app (op ⦋0⦌) z := fun a b z =>
    congrArg (fun s => (s.app (op (zeroIndex 0))).app (op ⦋0⦌) z) (lift_snd a b)
  have h₀ : SSet.π₀.mk ((X.map (d 0).op).app (op ⦋0⦌) w₁) =
      SSet.π₀.mk ((X.map (toZero K₀).op).app (op ⦋0⦌) x) := by
    have := congrArg (SSet.mapπ₀ (fst (X.obj (op K₀)) (X.obj (op K₀)))) key
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    have e := (congrArg SSet.π₀.mk (efst _ _ _)).symm.trans
      (this.trans (congrArg SSet.π₀.mk (efst _ _ _)))
    have hl : ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 0))).app
        (op ⦋0⦌) w₁ = (X.map (d 0).op).app (op ⦋0⦌) w₁ := rfl
    have hr : ∀ z, ((X.objPoint x).app (op (zeroIndex 0))).app (op ⦋0⦌) z =
        (X.map (toZero K₀).op).app (op ⦋0⦌) x := fun z => by
      exact econst _ z
    exact (congrArg SSet.π₀.mk hl).symm.trans (e.trans (congrArg SSet.π₀.mk (hr _)))
  have h₁ : SSet.π₀.mk ((X.map (d 1).op).app (op ⦋0⦌) w₁) =
      SSet.π₀.mk ((X.map (toZero K₀).op).app (op ⦋0⦌) y) := by
    have := congrArg (SSet.mapπ₀ (snd (X.obj (op K₀)) (X.obj (op K₀)))) key
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    have e := (congrArg SSet.π₀.mk (esnd _ _ _)).symm.trans
      (this.trans (congrArg SSet.π₀.mk (esnd _ _ _)))
    have hl : ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 0))).app
        (op ⦋0⦌) w₁ = (X.map (d 1).op).app (op ⦋0⦌) w₁ := rfl
    have hr : ∀ z, ((X.objPoint y).app (op (zeroIndex 0))).app (op ⦋0⦌) z =
        (X.map (toZero K₀).op).app (op ⦋0⦌) y := fun z => by
      exact econst _ z
    exact (congrArg SSet.π₀.mk hl).symm.trans (e.trans (congrArg SSet.π₀.mk (hr _)))
  have hface : ∀ i : Fin 2,
      (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K₀).app (op ⦋0⦌)
        ((X.map (d i).op).app (op ⦋0⦌) w₁)).down).1.2 (0 : Fin 1) =
      (((closedCells.toCell n (n := 1) (extendedFrGamma.{w} n) K₁).app (op ⦋0⦌) w₁).down).1.2
        (0 : Fin 1) := fun i =>
    (congrArg (fun q => (ULift.down q).1.2 (0 : Fin 1))
      (congrArg (fun s => s.app (op ⦋0⦌) w₁)
        (BraidedDualizability.FFT.relLooping_toCell_naturality n
          ((extendedFrGamma.{w} n).map (SegalGamma.unitHom (1 : ℕ))) (d i)))).trans
      (graph_map_loopIndexMap (d i) _ 0)
  constructor
  · intro hx
    have a := graph_toCell_eq_empty_of_π₀_mk_eq h₀.symm ((graph_toCell_map_toZero x K₀).trans hx)
    exact (graph_toCell_map_toZero y K₀).symm.trans
      (graph_toCell_eq_empty_of_π₀_mk_eq h₁ ((hface 1).trans ((hface 0).symm.trans a)))
  · intro hy
    have a := graph_toCell_eq_empty_of_π₀_mk_eq h₁.symm ((graph_toCell_map_toZero y K₀).trans hy)
    exact (graph_toCell_map_toZero x K₀).symm.trans
      (graph_toCell_eq_empty_of_π₀_mk_eq h₀ ((hface 0).trans ((hface 1).symm.trans a)))

/-- A morphism of closed cells joins two empty or two non-empty ones. -/
theorem isEmptyCell_iff_of_hom {x y : (closedCells n (n := 1) (extendedFrGamma.{w} n)).Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : IsEmptyCell x ↔ IsEmptyCell y :=
  hoCat.hom_induction (P := fun {x y} _ => IsEmptyCell x ↔ IsEmptyCell y)
    (fun _ => Iff.rfl) (fun _ a h => h.trans (isEmptyCell_iff_of_arrow a)) f

end HigherBord.extendedFrGamma

namespace PrTensor.FramedBordism

variable {n : ℕ} [NeZero n]
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ n) N]
  {Fr' : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- A vertex that is a closed framed manifold has no points exactly when the manifold is
empty. -/
theorem graph_eq_empty_iff_isEmpty {K : Fin n → SimplexCategory}
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M Fr) : p.1.2 0 = ∅ ↔ IsEmpty M := by
  obtain ⟨-, -, r, j, -, -, -, hs, -, -⟩ := h
  rw [GraphInf.support] at hs
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, Set.image_empty] at hs
    exact Set.range_eq_empty_iff.1 hs.symm
  · rw [Set.range_eq_empty, Set.image_eq_empty] at hs
    exact hs

/-- The closed cells of two closed framed manifolds have a morphism between them only when both
manifolds are empty or neither is. -/
theorem isEmpty_iff_of_hom
    {p q : (((extendedFrGamma.{w} n).obj (1 : ℕ)).obj (op (loopIndex n (zeroIndex 1)))) _⦋0⦌}
    (hp : PBordFrGamma.IsClosedFramedManifold
      (K := fun b => loopIndex n (zeroIndex 1) (loopDir b)) p.down M Fr)
    (hq : PBordFrGamma.IsClosedFramedManifold
      (K := fun b => loopIndex n (zeroIndex 1) (loopDir b)) q.down N Fr')
    (hu : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) p)
    (hu' : closedCells.HasUnitFaces n (extendedFrGamma.{w} n) (zeroIndex 1) q)
    (f : hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) p hu) ⟶
      hoCat.mk (closedCells.ofCell n (n := 1) (extendedFrGamma.{w} n) (zeroIndex 1) q hu')) :
    IsEmpty M ↔ IsEmpty N := by
  have h := extendedFrGamma.isEmptyCell_iff_of_hom f
  unfold extendedFrGamma.IsEmptyCell at h
  rw [closedCells.toCell_ofCell, closedCells.toCell_ofCell] at h
  exact (graph_eq_empty_iff_isEmpty hp).symm.trans (h.trans (graph_eq_empty_iff_isEmpty hq))

end PrTensor.FramedBordism
