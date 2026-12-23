import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceInverse
import Canon.Lemmas.Tangle.Higher.Colimit.Place.Point

/-!
# Tangles on the placed points of a tuple are placed for it

A family of tangles with the placed intervals on the placed points of a tuple, whose planes come
from the detours of frames that read the vectors of the entries through the derivative of
placing, is placed for the tuple in every choice of representatives.

## Main results

* `HigherTangle.Bridge.isPlaced_of_placePoint`.
-/

open Bundle ProjectionPath

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l r q : ℕ} {K : Fin (M + k) → SimplexCategory} {p : LevelTuple K l}

/-- Frames that read the vectors of an entry through the derivative of placing are the shifted
frames of a representative of the entry. -/
theorem eq_entryFrame_of_placeVec
    {β : Fin (DeltaN.numCells ((headIndex M k).obj K))}
    {τ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
      r k k (fun j => (K (Fin.natAdd M j)).len) l}
    (hτ : τ.graphInf = p.1.2 β) (y : τ.M)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
    (hA : ∀ z ∈ p.1.2 β, z.1.1 = y.1.toInf → A z.2.2 = placeVec M q z.1.1.1 z.1.2) :
    A = entryFrame τ M q squash 1 y := by
  refine ContinuousLinearMap.ext fun w => ?_
  let z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l :=
    ((y.1.toInf, (extendZero r (entryVec τ y w).1, (entryVec τ y w).2)),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit w)
  have hz : z ∈ p.1.2 β := hτ ▸ ⟨⟨(y.1, entryVec τ y w), y.2, ((τ.triv y).symm w).2⟩,
    Prod.ext rfl (congrArg (TotalSpace.mk' _ PUnit.unit) ((τ.triv y).apply_symm_apply w))⟩
  refine (hA z hz rfl).trans ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    refine (euclid_addCases_castAdd _ _ i).trans ?_
    refine Eq.trans ?_ (shiftLin_padVec_castAdd 1
      (fun j => deriv squash (extendZero r y.1.1 j)) (entryVec τ y w) i).symm
    simp [z, Total.toInf]
  | right j =>
    refine (euclid_addCases_natAdd _ _ j).trans ?_
    exact (padVec_natAdd (entryVec τ y w) j).symm.trans (shiftLin_natAdd _ j).symm

/-- **A tangle on the placed points is placed.** -/
theorem isPlaced_of_placePoint (hp : IsBoundedTuple r p) (hkq : k ≤ q) (hqM : q ≤ M)
    (T : TangSimplex 0 M k (fun i => (K i).len) l) (hI : T.I = placeIntervals p)
    (hM : T.M = placePoint q p '' ⋃ β, GraphInf.support _ _ (p.1.2 β))
    (frame : T.M → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
    (hframe : ∀ β, ∀ z ∈ p.1.2 β, ∀ t : T.M, t.1 = placePoint q p z.1.1 →
      frame t z.2.2 = placeVec M q z.1.1.1 z.1.2)
    (hplanes : ∀ (t : T.M) s, T.complPath t s = RangeProjection.proj
      (detour (auxIncl hkq hqM) (frame t) (tailIncl M k).toContinuousLinearMap s)) :
    IsPlaced q r hkq hqM T p := by
  choose σ hσI hσ using hp
  let τ : (∀ i : Fin M, Fin (K (Fin.castAdd k i)).len) →
      StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        r k k (fun j => (K (Fin.natAdd M j)).len) l :=
    fun c => σ (DeltaN.cellEquiv ((headIndex M k).obj K) c)
  have hsupp : ∀ β (y : Total r k l), y ∈ (σ β).M → y.toInf ∈ GraphInf.support _ _ (p.1.2 β) :=
    fun β y hy => by
      rw [← hσ β, GraphInf.support, (σ β).image_graphInf]
      exact ⟨y, hy, rfl⟩
  have hpt : ∀ β (y : Total r k l), y ∈ (σ β).M → placePoint q p y.toInf =
      placedPoint q M (centreOf (K := fun i => (K i).len)
        ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm β)) y := fun β y hy => by
    refine congrArg joinTotal (Prod.ext (funext fun i => ?_) rfl)
    change mix q 1 (placeCentre p y.toInf) squash y.toInf.1 i = _
    rw [placeCentre_eq (hsupp β y hy)]
    rfl
  refine ⟨fun i => (congrFun hI _).trans (placeIntervals_castAdd p i),
    fun j => (congrFun hI _).trans (placeIntervals_natAdd p j), τ, fun c => hσ _, ?_,
    fun c y t ht s => ?_⟩
  · rw [hM]
    ext t
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨z, ⟨β, hz⟩, rfl⟩
      rw [← hσ β, GraphInf.support, (σ β).image_graphInf] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hβ := (DeltaN.cellEquiv ((headIndex M k).obj K)).apply_symm_apply β
      exact ⟨(DeltaN.cellEquiv ((headIndex M k).obj K)).symm β, y,
        (congrArg (fun γ => y ∈ (σ γ).M) hβ).mpr hy, (hpt β y hy).symm⟩
    · rintro ⟨c, y, hy, rfl⟩
      refine ⟨y.toInf, ⟨_, hsupp _ y hy⟩, (hpt _ y hy).trans ?_⟩
      exact congrArg (fun d => placedPoint q M (centreOf (K := fun i => (K i).len) d) y)
        ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm_apply_apply c)
  · rw [hplanes t s, entryPath, eq_entryFrame_of_placeVec (hσ _) y (frame t) fun z hz e =>
      hframe _ z hz t (ht.trans ?_)]
    rw [e, hpt _ y.1 y.2]
    exact (congrArg (fun d => placedPoint q M (centreOf (K := fun i => (K i).len) d) y.1)
      ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm_apply_apply c)).symm

end HigherTangle.Bridge
