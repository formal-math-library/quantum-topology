import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceLeg
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalencePlaced
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMap

/-!
# Placing is inverse to the comparison with framed bordisms

A map to the colimit that sends the tuples bounded by `r` to their placed tangles at the stage
`k + r` sends every tangle to the end of its move, so that the comparison of the colimit with
framed bordisms is a weak equivalence as soon as this map is a right inverse up to homotopy.

## Main results

* `HigherTangle.Bridge.IsPlaced`: a tangle placed for a tuple.
* `HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence_one_of_place`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

section Placed

variable {M k l : ℕ} {K : Fin (M + k) → SimplexCategory}

/-- A tangle placed with the shift by `q` for a tuple bounded by `r`: it has the standard
intervals in the first directions, and for representatives of the entries of the tuple its points
are their placed points and its planes those of their paths of frames. -/
def IsPlaced (q r : ℕ) (hkq : k ≤ q) (hqM : q ≤ M)
    (T : TangSimplex 0 M k (fun i => (K i).len) l)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
        (DeltaN.numCells ((headIndex M k).obj K)) (fun j => ((tailIndex M k).obj K j).len) l) :
    Prop :=
  (∀ i : Fin M, T.I (Fin.castAdd k i) = standardIntervals _ l) ∧
    (∀ j : Fin k, T.I (Fin.natAdd M j) = p.1.1 j) ∧
    ∃ τ : (∀ i : Fin M, Fin (K (Fin.castAdd k i)).len) →
      StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
        r k k (fun j => (K (Fin.natAdd M j)).len) l,
      (∀ c, (τ c).graphInf = p.1.2 (DeltaN.cellEquiv ((headIndex M k).obj K) c)) ∧
      T.M = ⋃ c, placedPoint q M (centreOf (K := fun i => (K i).len) c) '' (τ c).M ∧
      ∀ c (y : (τ c).M) (z : T.M),
          z.1 = placedPoint q M (centreOf (K := fun i => (K i).len) c) y.1 →
        ∀ s, T.complPath z s = RangeProjection.proj (entryPath (τ c) hkq hqM y s)

/-- The end of the move of a thin family is the tangle placed for its tuple. -/
theorem movedTang_one_eq_of_isPlaced {q r : ℕ} {σ T : TangSimplex 0 M k (fun i => (K i).len) l}
    (h : IsThin σ q) (hkq : k ≤ q) (hqM : q ≤ M) (hM : q + r ≤ M)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1)
    (hT : IsPlaced q r hkq hqM T σ.bordTuple) :
    movedTang h (fun _ => 1) hkq hqM hK = T := by
  obtain ⟨hhead, htail, τ, hτ, hpts, hplanes⟩ := hT
  refine movedTang_one_eq (τ := τ) (fun c => (hτ c).trans ?_) h hkq hqM hM hK T hhead htail hpts
    hplanes
  exact congrArg (fun e => (σ.framedPiece e).graphInf)
    ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm_apply_apply c)

end Placed

variable {m k : ℕ} {K₀ : Fin (m + k) → SimplexCategory} {c : Cocone (tangSequence m k)}

/-- The tuple of a tangle of a stage is that of its map to framed bordisms. -/
theorem bordTuple_stage {n : ℕ} {L : SimplexCategoryᵒᵖ} (σ : StageSimplex K₀ n L.unop.len) :
    (toStageTuples K₀ n).app L
        ((((tangSequenceCocone m k).ι.app n).app ((1 : Fin 2), op K₀)).app L σ) =
      ((Tang.toBord (m + n) k).app (op (stageIndex K₀ n))).app L σ := by
  rw [← tangSequenceCocone_app_toStageTuples K₀ n]
  rfl

/-- The tuple of a stabilised tangle is the tuple of the tangle. -/
theorem bordTuple_stabStage {j n : ℕ} (h : j ≤ n) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) :
    (toStageTuples K₀ n).app L
        ((((tangSequenceCocone m k).ι.app j).app ((1 : Fin 2), op K₀)).app L σ) =
      TangSimplex.bordTuple (K := stageIndex K₀ n) (stabStage h σ) :=
  ((congrArg ((toStageTuples K₀ n).app L)
    (toColimit_stabStage (c := tangSequenceCocone m k) h σ).symm).trans
      (bordTuple_stage (stabStage h σ)) :)

/-- The tuple of a tangle of the stage `j` is bounded by `m + j` at every stage. -/
theorem isBoundedTuple_cocone {j : ℕ} (n : ℕ) {L : SimplexCategoryᵒᵖ}
    (σ : StageSimplex K₀ j L.unop.len) :
    IsBoundedTuple (m + j) ((toStageTuples K₀ n).app L
      ((((tangSequenceCocone m k).ι.app j).app ((1 : Fin 2), op K₀)).app L σ)) := by
  let x := (((tangSequenceCocone m k).ι.app j).app ((1 : Fin 2), op K₀)).app L σ
  have h0 : IsBoundedTuple (m + j) ((toStageTuples K₀ j).app L x) :=
    (congrArg (IsBoundedTuple (m + j)) ((bordTuple_stabStage le_rfl σ).trans
      (congrArg (TangSimplex.bordTuple (K := stageIndex K₀ j)) (stabStage_refl σ)))).mpr
      fun β => ⟨σ.framedPiece ((DeltaN.cellEquiv _).symm β), rfl, rfl⟩
  have e : (stageTransport K₀ j n).app L ((toStageTuples K₀ j).app L x) =
      (toStageTuples K₀ n).app L x := by
    rw [← toStageTuples_transport K₀ j n]
    rfl
  change IsBoundedTuple (m + j) ((toStageTuples K₀ n).app L x)
  rw [← e]
  exact isBoundedTuple_map_eqToHom _ _ h0

/-- The shift by `m + k` fits in the stage `k + r`. -/
theorem shift_le_stage (m k r : ℕ) : m + k ≤ m + (k + r) := by omega

/-- **The comparison at a level of tangles is a weak equivalence** when a right inverse up to
homotopy sends the tuples bounded by `r` to tangles placed for them at the stage `k + r`. -/
theorem isWeakEquivalence_desc_tangSequence_one_of_place (hc : IsColimit c)
    (place : ∀ r L (p : (stageTuples K₀ (k + r)).obj L), IsBoundedTuple r p →
      ((Tang 0 (m + (k + r)) k).obj (op (stageIndex K₀ (k + r)))).obj L)
    (isPlaced : ∀ r L p (h : IsBoundedTuple r p),
      IsPlaced (K := stageIndex K₀ (k + r)) (m + k) r (Nat.le_add_left k m)
        (shift_le_stage m k r) (place r L p h) p)
    (g : (tangSequenceCocone m k).pt.obj ((1 : Fin 2), op K₀) ⟶ c.pt.obj ((1 : Fin 2), op K₀))
    (hg : HomotopyClass.mk (g ≫ (hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) =
      HomotopyClass.mk (𝟙 _))
    (hgx : ∀ r L x (h : IsBoundedTuple r ((toStageTuples K₀ (k + r)).app L x)),
      g.app L x = ((c.ι.app (k + r)).app ((1 : Fin 2), op K₀)).app L
        (place r L ((toStageTuples K₀ (k + r)).app L x) h)) :
    IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) := by
  refine isWeakEquivalence_desc_tangSequence_one_of_inverse hc g hg fun j L σ => ?_
  rw [hgx (m + j) L _ (isBoundedTuple_cocone _ σ)]
  refine congrArg (toColimit c) ?_
  refine movedTang_one_eq_of_isPlaced (r := m + j) _ _ _ (by omega) _ ?_
  have hj : j ≤ k + (m + j) := by omega
  have key : ∀ p, p = TangSimplex.bordTuple (K := stageIndex K₀ (k + (m + j))) (stabStage hj σ) →
      ∀ hp, IsPlaced (K := stageIndex K₀ (k + (m + j))) (m + k) (m + j) (Nat.le_add_left k m)
        (shift_le_stage m k (m + j)) (place (m + j) L p hp)
          (TangSimplex.bordTuple (K := stageIndex K₀ (k + (m + j))) (stabStage hj σ)) := by
    rintro p rfl hp
    exact isPlaced _ _ _ hp
  exact key _ (bordTuple_stabStage hj σ) (isBoundedTuple_cocone _ σ)

end HigherTangle.Bridge
