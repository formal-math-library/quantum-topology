/-
Closed framed manifolds and the loops of their mapping classes among the closed cells of the
framed bordisms.
-/
import Canon.Lemmas.PrTensor.FramedBordismFaces
import Canon.PrTensor.FramedFieldTheory

/-!
# Loops of closed framed manifolds in the closed cells of the framed bordisms

A closed framed manifold is a closed cell of the framed bordisms, and a mapping loop at it lies
strictly between the intervals of the bordism, so it lifts to a loop of closed cells.

## Main results

* `PrTensor.FramedBordism.exists_loop_two`, `PrTensor.FramedBordism.exists_loop_three`: every
  framed mapping class of a closed framed surface or 3-manifold has a loop of closed cells at
  it, starting at every marking.
-/

universe u

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped Manifold ContDiff

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- The points of a mapping loop lie strictly between its intervals. -/
theorem IsMappingLoop.between
    {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {hF : Manifold.IsTangentFraming F}
    {a : Manifold.FramedMCG hF} (h : PBordFrGamma.IsMappingLoop γ M hF j a) :
    ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (γ.1.2 0), ∀ i,
      (γ.1.1 i).b 0 z.2.2 < z.2.1 i ∧ z.2.1 i < (γ.1.1 i).a (Fin.last _) z.2.2 := by
  obtain ⟨-, -, φ, r', J, -, -, -, -, -, -, hs, hgap, -⟩ := h
  intro z hz i
  rw [hs] at hz
  obtain ⟨⟨s, x⟩, rfl⟩ := hz
  exact hgap s x i

/-- Every mapping class has a mapping loop at a vertex that is the closed framed manifold,
starting at every map that marks it. -/
theorem IsMarking.exists_loop {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} (hj : PBordFrGamma.IsMarking p M F j)
    {hF : Manifold.IsTangentFraming F} (a : Manifold.FramedMCG hF) :
    ∃ γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌,
      (∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i) γ = p) ∧
        PBordFrGamma.IsMappingLoop γ M hF j a :=
  exists_loop_isMappingLoop h.1 hF p j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1
    (fun x i => h.between (Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
      (by rw [hj.2.2.2.1]; exact ⟨x, rfl⟩) i) hj.2.2.2.2 a

end PBordFrGamma

end HigherBord

namespace PrTensor.FramedBordism

variable {n : ℕ}

/-- A path of framed bordisms that lies strictly between its intervals has unit faces. -/
theorem comp_map_eq_of_between {K L : Fin (n + 1) → SimplexCategory} (φ : L ⟶ K)
    (γ : Δ[1] ⟶ ((framedBord.{u} n).obj (1 : ℕ)).obj (op K))
    {y : (((framedBord.{u} n).obj (1 : ℕ)).obj (op K)) _⦋1⦌} (hy : SSet.yonedaEquiv γ = y)
    (hK : ∀ i : Fin n, (K i.castSucc).len = 1)
    (hgap : ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (y.down.1.2 0), ∀ i,
      (y.down.1.1 i).b 0 z.2.2 < z.2.1 i ∧ z.2.1 i < (y.down.1.1 i).a (Fin.last _) z.2.2)
    (i : Fin (n + 1)) (hi : (i : ℕ) < n)
    (hφ : ∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) :
    γ ≫ ((framedBord.{u} n).obj (1 : ℕ)).map φ.op =
      ((γ ≫ ((framedBord.{u} n).map (SegalGamma.zeroHom (1 : ℕ))).app (op K)) ≫
        ((framedBord.{u} n).map (SegalGamma.unitHom (1 : ℕ))).app (op K)) ≫
          ((framedBord.{u} n).obj (1 : ℕ)).map φ.op := by
  subst hy
  refine SSet.yonedaEquiv.injective ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ((map_eq_of_between φ _ hK hgap i hi hφ).trans ?_)
  exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (SSet.yonedaEquiv_comp _ _))))).symm

/-- The end of a path of framed bordisms, read through its edge. -/
theorem intervalVertex_comp_eq {K : Fin (n + 1) → SimplexCategory}
    (γ : Δ[1] ⟶ ((framedBord.{u} n).obj (1 : ℕ)).obj (op K)) (i : Fin 2)
    {y : (((framedBord.{u} n).obj (1 : ℕ)).obj (op K)) _⦋1⦌} (hy : SSet.yonedaEquiv γ = y)
    {p : (((framedBord.{u} n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : StableStrTuple.spatial (fun _ : Fin 1 => i) y.down = p.down) :
    intervalVertex i ≫ γ = SSet.const p := by
  subst hy
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  have hv : SSet.yonedaEquiv (intervalVertex i) =
      (Δ[1] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv (𝟙 _)) := by
    ext t
    fin_cases t
    rfl
  refine ((congrArg (γ.app (op ⦋0⦌)) hv).trans
    (congrArg (fun f => f (SSet.yonedaEquiv (𝟙 Δ[1])))
      (γ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))).trans ?_
  have e : γ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.yonedaEquiv γ :=
    (SSet.yonedaEquiv_comp (𝟙 _) γ).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp γ))
  exact (congrArg ((((framedBord.{u} n).obj (1 : ℕ)).obj (op K)).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) e).trans (ULift.ext _ _ h)

section Two

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 2) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x}
  {p : (((framedBord.{u} 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}

/-- Every framed mapping class of a closed framed surface has a path of closed cells from it to
itself over a mapping loop, in each form of the multi-index of its end. -/
theorem exists_path_two (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 2 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {hFr : Manifold.IsTangentFraming Fr} (a : Manifold.FramedMCG hFr) {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1) :
    ∃ q : Δ[1] ⟶ (closedCells 2 (framedBord.{u} 2)).obj (op K),
      (∀ i : Fin 2, intervalVertex i ≫ q = SSet.const (((closedCells 2 (framedBord.{u} 2)).map
        (eqToHom (congrArg op hK.symm))).app (op ⦋0⦌)
          (closedCells.ofCell 2 (framedBord.{u} 2) (zeroIndex 1) p (hasUnitFaces_two h)))) ∧
      PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
        (q ≫ closedCells.toCell 2 (framedBord.{u} 2) K))) M hFr j a := by
  subst hK
  obtain ⟨γ, hγ, hl⟩ := hj.exists_loop h a
  obtain ⟨q, hq, hv⟩ := closedCells.exists_path 2 (F := framedBord.{u} 2) rfl
    (SSet.yonedaEquiv.symm (ULift.up γ))
    (fun _ φ i hi hφ => comp_map_eq_of_between φ _ (Equiv.apply_symm_apply _ _) (fun i => h.1 i)
      hl.between i hi hφ) p (hasUnitFaces_two h)
    (fun i => intervalVertex_comp_eq _ i (Equiv.apply_symm_apply _ _) ((hγ i).trans
      (congrArg ULift.down (congrArg (fun t => t.app (op ⦋0⦌) p)
        (((framedBord.{u} 2).obj (1 : ℕ)).map_id _)).symm)))
  refine ⟨q, hv, ?_⟩
  have e : SSet.yonedaEquiv (q ≫ closedCells.toCell 2 (framedBord.{u} 2) (zeroIndex 1)) =
      ULift.up γ :=
    (congrArg SSet.yonedaEquiv hq).trans (Equiv.apply_symm_apply _ _)
  exact e ▸ hl

/-- Every framed mapping class of a closed framed surface has a loop of closed cells at it that
starts at a given marking. -/
theorem exists_loop_two (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 2 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {hFr : Manifold.IsTangentFraming Fr} (a : Manifold.FramedMCG hFr) :
    ∃ q : Δ[1] ⟶ (closedCells 2 (framedBord.{u} 2)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 2 (framedBord.{u} 2)).objZero
        (closedCells.ofCell 2 (framedBord.{u} 2) (zeroIndex 1) p (hasUnitFaces_two h))) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 2 (framedBord.{u} 2)).objZero
        (closedCells.ofCell 2 (framedBord.{u} 2) (zeroIndex 1) p (hasUnitFaces_two h))) ∧
      PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
        (q ≫ closedCells.toCell 2 (framedBord.{u} 2)
          ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) M hFr j a := by
  have hK : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) = zeroIndex 1 := funext fun i => by
    fin_cases i
    rfl
  obtain ⟨q, hv, hl⟩ := exists_path_two h hj a hK
  have hz : eqToHom (congrArg op hK.symm) = (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [hz] at hv
  exact ⟨q, hv 0, hv 1, hl⟩

end Two

section Three

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
  {p : (((framedBord.{u} 3).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- Every framed mapping class of a closed framed 3-manifold has a path of closed cells from it to
itself over a mapping loop, in each form of the multi-index of its end. -/
theorem exists_path_three (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 3 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {hFr : Manifold.IsTangentFraming Fr} (a : Manifold.FramedMCG hFr) {K : Fin 1 → SimplexCategory} (hK : K = zeroIndex 1) :
    ∃ q : Δ[1] ⟶ (closedCells 3 (framedBord.{u} 3)).obj (op K),
      (∀ i : Fin 2, intervalVertex i ≫ q = SSet.const (((closedCells 3 (framedBord.{u} 3)).map
        (eqToHom (congrArg op hK.symm))).app (op ⦋0⦌)
          (closedCells.ofCell 3 (framedBord.{u} 3) (zeroIndex 1) p (hasUnitFaces_three h)))) ∧
      PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
        (q ≫ closedCells.toCell 3 (framedBord.{u} 3) K))) M hFr j a := by
  subst hK
  obtain ⟨γ, hγ, hl⟩ := hj.exists_loop h a
  obtain ⟨q, hq, hv⟩ := closedCells.exists_path 3 (F := framedBord.{u} 3) rfl
    (SSet.yonedaEquiv.symm (ULift.up γ))
    (fun _ φ i hi hφ => comp_map_eq_of_between φ _ (Equiv.apply_symm_apply _ _) (fun i => h.1 i)
      hl.between i hi hφ) p (hasUnitFaces_three h)
    (fun i => intervalVertex_comp_eq _ i (Equiv.apply_symm_apply _ _) ((hγ i).trans
      (congrArg ULift.down (congrArg (fun t => t.app (op ⦋0⦌) p)
        (((framedBord.{u} 3).obj (1 : ℕ)).map_id _)).symm)))
  refine ⟨q, hv, ?_⟩
  have e : SSet.yonedaEquiv (q ≫ closedCells.toCell 3 (framedBord.{u} 3) (zeroIndex 1)) =
      ULift.up γ :=
    (congrArg SSet.yonedaEquiv hq).trans (Equiv.apply_symm_apply _ _)
  exact e ▸ hl

/-- Every framed mapping class of a closed framed 3-manifold has a loop of closed cells at it that
starts at a given marking. -/
theorem exists_loop_three (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin 3 → ℝ)} (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j)
    {hFr : Manifold.IsTangentFraming Fr} (a : Manifold.FramedMCG hFr) :
    ∃ q : Δ[1] ⟶ (closedCells 3 (framedBord.{u} 3)).zeroSlice _⦋0⦌,
      intervalVertex 0 ≫ q = SSet.const ((closedCells 3 (framedBord.{u} 3)).objZero
        (closedCells.ofCell 3 (framedBord.{u} 3) (zeroIndex 1) p (hasUnitFaces_three h))) ∧
      intervalVertex 1 ≫ q = SSet.const ((closedCells 3 (framedBord.{u} 3)).objZero
        (closedCells.ofCell 3 (framedBord.{u} 3) (zeroIndex 1) p (hasUnitFaces_three h))) ∧
      PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
        (q ≫ closedCells.toCell 3 (framedBord.{u} 3)
          ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) M hFr j a := by
  have hK : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) = zeroIndex 1 := funext fun i => by
    fin_cases i
    rfl
  obtain ⟨q, hv, hl⟩ := exists_path_three h hj a hK
  have hz : eqToHom (congrArg op hK.symm) = (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  rw [hz] at hv
  exact ⟨q, hv 0, hv 1, hl⟩

end Three

end PrTensor.FramedBordism
