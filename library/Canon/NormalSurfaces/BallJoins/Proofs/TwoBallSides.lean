/-
A closed manifold whose two sides are balls is the 3-sphere.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.FaceRegions
import Canon.NormalSurfaces.BallJoins.Proofs.GluedFillings

/-!
# Two sides that are balls

When the tetrahedra of a closed 3-manifold are divided into two sides, each of which is connected
and a union of balls, the manifold is covered by two balls with a common frontier.

## Main results

* `NormalSurfaces.HasBallSide.swap`: exchanging the sides.
* `NormalSurfaces.nonempty_homeomorph_sphere_of_ballSides`: the 3-sphere.
-/

open Set Topology BallCut NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A filling read from the other side. -/
def BallFilling.swap {X : Type*} [TopologicalSpace X] {R : Set X} {side side' : Bool → Set X}
    (F : BallFilling R side) (h : ∀ b, side' b = side (!b)) : BallFilling R side' where
  index := F.index
  finite := F.finite
  colour i := !F.colour i
  part := F.part
  block := F.block
  isClosed_part := F.isClosed_part
  isConnected_part := F.isConnected_part
  disjoint_part i j hij hc := F.disjoint_part i j hij (by simpa using hc)
  iUnion_part b := by
    rw [h, ← F.iUnion_part]
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
    exact exists_congr fun i => and_congr_left' (by cases b <;> simp)
  block_inter := F.block_inter
  isBallPair_block := F.isBallPair_block
  isBallPair_cap := F.isBallPair_cap
  disjoint_block := F.disjoint_block
  iUnion_block := F.iUnion_block

/-- The solid of the other colour. -/
theorem BallFilling.solid_swap {X : Type*} [TopologicalSpace X] {R : Set X}
    {side side' : Bool → Set X} (F : BallFilling R side) (h : ∀ b, side' b = side (!b))
    (b : Bool) : (F.swap h).solid b = F.solid (!b) := by
  ext x
  simp only [BallFilling.solid, BallFilling.swap, mem_iUnion, Subtype.exists, exists_prop]
  exact exists_congr fun i => and_congr_left' (by cases b <;> simp)

/-- Exchanging the sides exchanges their glued solids. -/
theorem HasBallSide.swap {side side' : τ → Bool → Set (stdSimplex ℝ (Fin 4))} {b : Bool}
    (hb : HasBallSide g side b) (h : ∀ t c, side' t c = side t (!c)) :
    HasBallSide g side' (!b) := fun F' => by
  have h' : ∀ t c, side t c = side' t (!c) := fun t c => by rw [h, Bool.not_not]
  have := hb fun t => (F' t).swap (h' t)
  simp only [gluedSolid, BallFilling.solid_swap] at this
  exact this

/-- A nonempty open set of a tetrahedron does not lie in both solids. -/
theorem exists_notMem_both {side : Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : BallFilling simplexBoundary side)
    {U : Set (stdSimplex ℝ (Fin 4))} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ U ⊆ F.solid true ∩ F.solid false := by
  intro hsub
  have hblock : ∀ z ∈ U, ∀ i, z ∈ F.block i → ∃ j : {j // j ≠ i}, z ∈ F.block i ∩ F.block j := by
    intro z hz i hi
    obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 (hsub hz).1
    obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 (hsub hz).2
    by_cases h : j = i
    · exact ⟨⟨k, fun e => by rw [e, ← h, hj] at hk; cases hk⟩, hi, hzk⟩
    · exact ⟨⟨j, h⟩, hi, hzj⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨⟨i, _⟩, hi⟩ := mem_iUnion.1 (hsub hx).1
  obtain ⟨z, hzU, hzi, hzn⟩ :=
    mem_closure_iff.1 ((subset_closure_sdiff_of_isBallPair (F.isBallPair_block i)) hi) U hU hx
  exact hzn (.inr (mem_iUnion.2 (hblock z hzU i hzi)))

/-- A nonempty open set of a tetrahedron has an inner point. -/
theorem exists_notMem_simplexBoundary {U : Set (stdSimplex ℝ (Fin 4))} (hU : IsOpen U)
    (hne : U.Nonempty) :
    (U \ simplexBoundary).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz, -, hzn⟩ :=
    mem_closure_iff.1 ((subset_closure_sdiff_of_isBallPair isBallPair_tetrahedron) (mem_univ x))
        U hU hx
  exact ⟨z, hz, hzn⟩

/-- **A closed manifold of which both sides are connected unions of balls is the 3-sphere.** -/
theorem nonempty_homeomorph_sphere_of_ballSides [Finite τ]
    (hM : TopManifold.IsClosedManifold 3 g.space) {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : ∀ t, BallFilling simplexBoundary (side t))
    (hball : ∀ b, IsBallUnion (gluedSolid g F b))
    (hconn : ∀ b, IsConnected (gluedSolid g F b)) :
    Nonempty (g.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := g.t2Space_space
  obtain ⟨T, hT⟩ := (hball true).exists_isBallPair (hconn true)
  obtain ⟨R, hR⟩ := (hball false).exists_isBallPair (hconn false)
  set A := gluedSolid g F true
  set B := gluedSolid g F false
  have hcov : A ∪ B = univ := eq_univ_of_forall fun z => Quot.inductionOn z fun ⟨t, y⟩ => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((F t).iUnion_block.superset (mem_univ y))
    cases hc : (F t).colour i
    · exact .inr (mem_iUnion.2 ⟨t, y, mem_iUnion.2 ⟨⟨i, hc⟩, hi⟩, rfl⟩)
    · exact .inl (mem_iUnion.2 ⟨t, y, mem_iUnion.2 ⟨⟨i, hc⟩, hi⟩, rfl⟩)
  -- an inner point of a tetrahedron is in a glued solid only through its own tetrahedron
  have hown : ∀ b t y, y ∉ simplexBoundary → Quot.mk g.Glued ⟨t, y⟩ ∈ gluedSolid g F b →
      y ∈ (F t).solid b := fun b t y hy h => by
    obtain ⟨u, w, hw, e⟩ := mem_iUnion.1 h
    have hy' : ∀ c, (y : Fin 4 → ℝ) c ≠ 0 := fun c hc => hy ⟨c, hc⟩
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1
      (eq_of_mk_eq_of_interior (p := ⟨t, y⟩) (q := ⟨u, w⟩) hy' e.symm)
    exact (eq_of_heq e').symm ▸ hw
  have hdisj : interior A ∩ interior B = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
    induction z using Quot.ind with
    | _ p =>
      obtain ⟨t, y⟩ := p
      have hc : Continuous fun y : (stdSimplex ℝ (Fin 4)) => (Quot.mk g.Glued ⟨t, y⟩ : g.space) :=
        continuous_quot_mk.comp continuous_sigmaMk
      have hopen : IsOpen ((fun y => Quot.mk g.Glued ⟨t, y⟩) ⁻¹' (interior A ∩ interior B) ∩
          simplexBoundaryᶜ) := by
        exact ((isOpen_interior.inter isOpen_interior).preimage hc).inter
          (F t).isClosed_sphere.isOpen_compl
      obtain ⟨w, hw, hwn⟩ := exists_notMem_simplexBoundary
        ((isOpen_interior.inter isOpen_interior).preimage hc) ⟨y, hz⟩
      exact exists_notMem_both (F t) hopen ⟨w, hw, hwn⟩
        fun v hv => ⟨hown true t v hv.2 (interior_subset hv.1.1),
          hown false t v hv.2 (interior_subset hv.1.2)⟩
  have key : ∀ {K L T' : Set g.space}, IsClosed K → IsBallPair (EuclideanSpace ℝ (Fin 3))
      L T' → K ∪ L = univ →
      interior K ∩ interior L = ∅ → K ∩ L = frontier K := by
    intro K L T' hK hL hKL hd
    rw [hK.frontier_eq]
    refine Subset.antisymm (fun z hz => ⟨hz.1, fun hzi => ?_⟩) fun z hz => ⟨hz.1, ?_⟩
    · obtain ⟨w, hwi, hwL, hwn⟩ := mem_closure_iff.1 ((subset_closure_sdiff_of_isBallPair
        (isBallPair_frontier hM hL)) hz.2) _ isOpen_interior hzi
      exact hd.subset ⟨hwi, by_contra fun h => hwn ⟨subset_closure hwL, h⟩⟩
    · by_contra hzL
      exact hz.2 (interior_maximal (fun w hw => (hKL.superset (mem_univ w)).resolve_right hw)
        hL.isClosed.isOpen_compl hzL)
  have h1 := key hT.isClosed hR hcov hdisj
  have h2 := key hR.isClosed hT (by rwa [union_comm]) (by rwa [inter_comm])
  exact nonempty_homeomorph_sphere_of_two_balls hM hT hR hcov h1
    (h1.symm.trans ((inter_comm A B).trans h2))

end NormalSurfaces
