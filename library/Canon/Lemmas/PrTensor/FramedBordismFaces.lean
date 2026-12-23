/-
Closed framed manifolds have empty faces among the framed bordisms.
-/
import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bordism.Higher.MappingLoop
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Faces of closed framed manifolds

A bordism that lies strictly between its intervals has empty faces, so a closed framed manifold
is a closed cell of the framed bordisms, lifted to any higher universe and extended by a
constant last direction.

## Main results

* `PrTensor.FramedBordism.hasUnitFaces_two`, `PrTensor.FramedBordism.hasUnitFaces_three`:
  closed framed surfaces and 3-manifolds have unit faces.
-/

universe u

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped Manifold ContDiff

namespace HigherBord

/-- A bordism of the level `(1, …, 1)` all of whose points lie strictly between the intervals
has empty faces. -/
theorem StableStrTuple.reindex_eq_empty_of_between {n d l : ℕ} {F : Type} {X : Type}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {k k' : Fin d → ℕ}
    (hk : ∀ i, k i = 1) (p : StableStrTuple F E n d 1 k l)
    (hgap : ∀ z ∈ GraphInf.support F E (p.1.2 0), ∀ i,
      (p.1.1 i).b 0 z.2.2 < z.2.1 i ∧ z.2.1 i < (p.1.1 i).a (Fin.last _) z.2.2)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (i : Fin d) (hg : ∀ a b, g i a = g i b) :
    (p.reindex g).1.2 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hbox⟩
  obtain ⟨hb, ha⟩ := hgap z.1.1 ⟨z, hz, rfl⟩ i
  have h1 : (p.1.1 i).a (g i 0) z.1.1.2.2 < z.1.1.2.1 i := (hbox i).1
  have h2 : z.1.1.2.1 i < (p.1.1 i).b (g i (Fin.last (k' i))) z.1.1.2.2 := (hbox i).2
  rw [hg (Fin.last (k' i)) 0] at h2
  rcases Fin.eq_zero_or_eq_succ (g i 0) with hc | ⟨c, hc⟩
  · rw [hc] at h2
    exact lt_irrefl _ (hb.trans h2)
  · have hl : g i 0 = Fin.last (k i) := Fin.ext (by
      have := (g i 0).isLt
      have := congrArg Fin.val hc
      have := hk i
      simp only [Fin.val_succ, Fin.val_last] at *
      omega)
    rw [hl] at h1
    exact lt_irrefl _ (h1.trans ha)

namespace PBordFrGamma

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- The points of a closed framed manifold lie strictly between its intervals. -/
theorem IsClosedFramedManifold.between
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0), ∀ i,
      (p.1.1 i).b 0 z.2.2 < z.2.1 i ∧ z.2.1 i < (p.1.1 i).a (Fin.last _) z.2.2 := by
  obtain ⟨-, -, r, j, -, -, -, hs, hgap, -⟩ := h
  intro z hz i
  rw [hs] at hz
  obtain ⟨x, rfl⟩ := hz
  exact hgap x i

end PBordFrGamma

end HigherBord

namespace PrTensor.FramedBordism

variable {n : ℕ}

/-- A simplex of framed bordisms that lies strictly between its intervals has the faces of the
empty bordism of its intervals: a structure map that is constant in one of the first `n`
directions sends it to the same as its image under `⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩`. -/
theorem map_eq_of_between {K L : Fin (n + 1) → SimplexCategory} (φ : L ⟶ K)
    {l : SimplexCategory}
    (y : (((((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ))).obj (op K)).obj (op l))
    (hK : ∀ i : Fin n, (K i.castSucc).len = 1)
    (hgap : ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (y.down.1.2 0), ∀ i,
      (y.down.1.1 i).b 0 z.2.2 < z.2.1 i ∧ z.2.1 i < (y.down.1.1 i).a (Fin.last _) z.2.2)
    (i : Fin (n + 1)) (hi : (i : ℕ) < n)
    (hφ : ∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) :
    ((((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).map φ.op).app (op l) y =
      ((((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).map φ.op).app (op l)
        (((((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n).map
            (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op l)
          (((((PBordFrGamma n n ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor n).map
            (SegalGamma.zeroHom (1 : ℕ))).app (op K)).app (op l) y)) := by
  obtain ⟨i, rfl⟩ : ∃ j : Fin n, j.castSucc = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
  obtain ⟨p⟩ := y
  refine congrArg ULift.up ?_
  change StableStrTuple.reindex (fun j => (φ j.castSucc).toOrderHom) p =
    StableStrTuple.reindex (fun j => (φ j.castSucc).toOrderHom)
      ((StableStrTuple.gamma (SegalGamma.zeroHom (1 : ℕ)).hom.toFun p).gamma
        (SegalGamma.unitHom (1 : ℕ)).hom.toFun)
  refine (StableStrTuple.eq_empty_of_eq_empty _
    (StableStrTuple.reindex_eq_empty_of_between hK p hgap _ i hφ)).trans ?_
  refine Eq.trans ?_ (congrArg (StableStrTuple.reindex fun j => (φ j.castSucc).toOrderHom)
    ((congrArg (StableStrTuple.gamma (SegalGamma.unitHom (1 : ℕ)).hom.toFun)
      (StableStrTuple.gamma_eq_empty _ p)).trans (StableStrTuple.empty_gamma n p.1.1 _))).symm
  exact (StableStrTuple.empty_reindex n 1 p.1.1 _).symm

section Two

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 2) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x}
  {p : ((((PBordFrGamma 2 2 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor 2).obj (1 : ℕ)).obj
            (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}

/-- A closed framed surface has unit faces. -/
theorem hasUnitFaces_two (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) :
    closedCells.HasUnitFaces 2 ((PBordFrGamma 2 2 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor 2) (zeroIndex 1) p :=
  fun _ φ i hi hφ => map_eq_of_between φ p (fun i => h.1 i) h.between i hi hφ

end Two

section Three

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
  {p : ((((PBordFrGamma 3 3 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor 3).obj (1 : ℕ)).obj
            (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- A closed framed 3-manifold has unit faces. -/
theorem hasUnitFaces_three (h : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr) :
    closedCells.HasUnitFaces 3 ((PBordFrGamma 3 3 ⋙
        (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}) ⋙
          NUpleSimplicialSpace.extensionFunctor 3) (zeroIndex 1) p :=
  fun _ φ i hi hφ => map_eq_of_between φ p (fun i => h.1 i) h.between i hi hφ

end Three

end PrTensor.FramedBordism
