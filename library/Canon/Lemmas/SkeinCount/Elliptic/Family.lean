/-
The curves about an elliptic crossing of the flat brane as a family.
-/
import Canon.Lemmas.SkeinCount.Adapted.ModelHits
import Canon.Lemmas.SkeinCount.ChainNumber
import Canon.Lemmas.SkeinCount.Elliptic.Transverse
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.Walls.Family

/-!
# The family of an elliptic crossing

At the time `t` there is the disc with the parameter `t`, and after the time zero there is also the
annulus with the parameter `exp (-1 / t)`.  At the time zero the centre of the disc passes through
`ℝ³`, and the annuli begin as the disc with a node at its centre.

## Main definitions and results

* `SkeinsOnBranes.Elliptic.curve`: the family.
* `SkeinsOnBranes.Elliptic.chainNumber_disc`, `SkeinsOnBranes.Elliptic.chainNumber_annulus`: the
  linking numbers of the discs and of the annuli.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc Canon.Models.Annulus SkeinsOnBranes.Wall
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Elliptic

/-- The centre of the disc can be an elliptic node. -/
theorem isNodeSet_middle : IsNodeSet (fun p => discMap 0 (val p))
    ({s(Disc.middle, Disc.middle)} : Finset (Sym2 Surface)) := by
  intro p q h
  rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨rfl, Iff.rfl, fun _ => Disc.middle_mem_interior, fun q' h' => by
      rcases Sym2.eq_iff.1 (Finset.mem_singleton.1 h') with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl⟩

open Classical in
/-- The annulus with the parameter `exp (-1 / g)`, for `g = 0` the disc with a node at its
centre. -/
def smoothed (g : ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  if g = 0 then disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle
  else annulus (Real.exp (-1 / g))

theorem smoothed_zero :
    smoothed 0 = disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle := if_pos rfl

theorem smoothed_of_pos {g : ℝ} (hg : 0 < g) : smoothed g = annulus (Real.exp (-1 / g)) :=
  if_neg hg.ne'

/-- The family of the discs and of the annuli. -/
def curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  Sum.elim (fun t => disc t ∅ (isNodeSet_empty _)) fun g => smoothed g

/-- The annuli begin as the disc with a node at its centre. -/
theorem isomorphicWithNodes_half :
    (curve (half 0)).IsomorphicWithNodes (curve (Sum.inl 0)) {s(Disc.middle, Disc.middle)} := by
  show (smoothed (max 0 0)).IsomorphicWithNodes _ _
  rw [max_self, smoothed_zero]
  refine ⟨Diffeomorph.refl (𝓡∂ 2) Surface ∞, BorderedRiemannSurface.isBiholomorphism_refl,
    fun _ => rfl, ?_⟩
  show Sym2.map id '' _ = _
  rw [Sym2.map_id, image_id]
  rfl

theorem isModelPiece_half {g : ℝ} (hg : 0 < g) :
    (curve (half g)).IsModelPiece {x | square x < 1} (Flat.expand square)
      (ellipticDomain (Real.exp (-1 / g)))
      fun _ : Unit => ellipticSmoothing (Real.exp (-1 / g)) := by
  show (smoothed (max g 0)).IsModelPiece _ _ _ _
  rw [max_eq_left hg.le, smoothed_of_pos hg]
  exact isModelPiece_annulus (Real.exp_pos _)

theorem discMap_zero_middle : discMap 0 (val Disc.middle) = 0 := by
  rw [discMap, Disc.val_middle]
  funext k
  fin_cases k <;> simp [graph]

/-- The node is in the cylinder. -/
theorem square_node {p : Surface} (hp : p ∈ s(Disc.middle, Disc.middle)) :
    square (discMap 0 (val p)) < 1 := by
  have h : p = Disc.middle := by
    rcases Sym2.mem_iff.1 hp with h | h <;> exact h
  rw [h, discMap_zero_middle, isSquare_square.apply_zero]
  exact one_pos

/-- In any chart about its centre in which the disc is an elliptic branch, the parameter of the
branch gives the linking number. -/
theorem chainNumber_eq {t g s : ℝ} {U : Set (Fin 3 → ℂ)} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ} (ht : t ≠ 0)
    (hch : Flat.brane.IsAdaptedChart s U Φ) (hU : discMap t (val Disc.middle) ∈ U)
    (hD : (disc t ∅ (isNodeSet_empty _)).IsModelPiece U Φ univ fun _ : Unit => ellipticBranch g) :
    (disc t ∅ (isNodeSet_empty _)).chainNumber Flat.brane.toBraneFamily s =
    -(SignType.sign g : ℤ) := by
  classical
  rw [← NodalMap.finsum_chain_hits_ellipticBranch hch (isTransverse_disc ht s) hD,
    NodalMap.chainNumber, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ _ _ fun q hq => ⟨fun _ => ?_, fun _ => mem_univ _⟩
  by_contra hqU
  refine hq ?_
  beta_reduce
  split_ifs with hi
  · refine mul_eq_zero_of_right _ (Manifold.intersectionSign_of_ne ?_)
    exact (interior_disc t hi fun h => hqU (show discMap t (val q.1) ∈ U from h.symm ▸ hU)).2 q.2
  · rfl

/-- The linking number of the disc `t` is `-sgn t`. -/
theorem chainNumber_disc {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    (disc t ∅ (isNodeSet_empty _)).chainNumber Flat.brane.toBraneFamily s =
    -(SignType.sign t : ℤ) := by
  refine chainNumber_eq ht (isSquare_square.isAdaptedChart s) ?_ (isModelPiece_disc t _)
  show square (discMap t (val Disc.middle)) < 1
  rw [discMap, square_graph, Disc.val_middle]
  simp

/-- The annuli have the linking number zero. -/
theorem chainNumber_annulus {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (annulus r).chainNumber Flat.brane.toBraneFamily s = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  split_ifs with hi
  · refine mul_eq_zero_of_right _ (Manifold.intersectionSign_of_ne ?_)
    exact (notMem_of_im_ne_zero fun h0 h1 => ringFactor_ne_one hr hi
      (eq_one_of_im_eq_zero (toPlane_ne_zero _ _) h0 h1)).2 q.2
  · rfl

/-- A transverse curve leaves the chain of the flat brane at its boundary, if the third coordinate
is constant there. -/
theorem leavesChain_flat {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {s : ℝ}
    (hu : u.IsTransverse Flat.brane.toBraneFamily s)
    (h : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.partialDeriv p 1 2 = 0) :
    u.LeavesChain Flat.brane.toBraneFamily s :=
  hu.leavesChain_of_orthogonal fun p hp m _ (τ : EuclideanSpace ℝ (Fin 3)) hτ => by
    have h1 : Flat.real τ = u.partialDeriv p 1 :=
      (DFunLike.congr_fun Flat.real.hasFDerivAt.hasMFDerivAt.mfderiv τ).symm.trans hτ
    have h2 : ((τ 2 : ℝ) : ℂ) = 0 :=
      (Flat.real_apply τ 2).symm.trans ((congrFun h1 2).trans (h p hp))
    exact (EuclideanSpace.inner_single_left (2 : Fin 3) (1 : ℝ) τ).trans
      (by simpa using Complex.ofReal_eq_zero.1 h2)

/-- The discs leave the chain at their boundary. -/
theorem leavesChain_disc {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    (disc t ∅ (isNodeSet_empty _)).LeavesChain Flat.brane.toBraneFamily s :=
  leavesChain_flat (isTransverse_disc ht s) fun _ hp => (boundary_disc t s hp).2

/-- The annuli leave the chain at their boundary. -/
theorem leavesChain_annulus {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (annulus r).LeavesChain Flat.brane.toBraneFamily s :=
  leavesChain_flat (isTransverse_annulus hr s) fun _ hp => (boundary_annulus hr s hp).2

end SkeinsOnBranes.Elliptic
