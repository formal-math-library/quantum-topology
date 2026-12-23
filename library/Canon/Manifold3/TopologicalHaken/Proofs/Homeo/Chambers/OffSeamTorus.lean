/-
A boundary torus of a chamber off the seam.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Chamber
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberWalls
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSeifert

/-!
# The boundary tori of a chamber off the seam

A boundary torus of a chamber off the seam is an end of the collar over a component of the
surface.  Read in the surface and pushed out along the collar it is the torus again, so a loop of
the torus at the base point of the chamber is a loop of the component, out along the collar.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.connectedComponentIn_end_subset`
* `LowDimensionalTopology.Chambers.ChamberTree.exists_torusEnd`
* `LowDimensionalTopology.Chambers.pieceHom_torusEnd`: the loops of the torus.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_offSeamTorus`: the torus fixes the wall behind it.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- A path and a loop with the ends renamed. -/
theorem trans_cast_loop {Y : Type*} [TopologicalSpace Y] {a x y z : Y} (γ : Path a x)
    (π : Path x y) (e : z = y) (c : Path y y) :
    (qmk (γ.trans (π.cast rfl e))).trans ((qmk (c.cast e e)).trans
        (qmk (γ.trans (π.cast rfl e))).symm) =
      (qmk γ).trans (((qmk π).trans ((qmk c).trans (qmk π).symm)).trans (qmk γ).symm) := by
  subst e
  simp [Path.Homotopic.Quotient.mk_trans, Canon.quotient_trans_symm,
    Path.Homotopic.Quotient.trans_assoc]

variable {X : Type} [TopologicalSpace X] {C : TwoSidedCut X} {A : Type*} [TopologicalSpace A]

/-- A loop of the set, out along the collar and back, is the pushed loop. -/
theorem trans_out_loop {a₀ : X} (k : C(A, C.surface)) (a₁ : A) (sg : ℝ)
    (q : Path a₀ (C.collar (k a₁, sg))) (w : Path a₁ a₁) :
    (((qmk q).trans (C.out (k a₁) sg).symm).trans
        (qmk (w.map (f := fun v => (k v : X)) (by fun_prop)))).trans
      ((qmk q).trans (C.out (k a₁) sg).symm).symm =
    (qmk q).trans ((qmk (w.map (f := fun v => C.collar (k v, sg))
      (C.isOpenEmbedding.continuous.comp (k.continuous.prodMk continuous_const)))).trans
        (qmk q).symm) := by
  have h : (C.out (k a₁) sg).symm.trans
      ((qmk (w.map (f := fun v => (k v : X)) (by fun_prop))).trans (C.out (k a₁) sg)) =
      qmk (w.map (f := fun v => C.collar (k v, sg))
        (C.isOpenEmbedding.continuous.comp (k.continuous.prodMk continuous_const))) :=
    mulEquivOfPath_outPath (C := C) (FundamentalGroup.fromPath (qmk (w.map k.continuous))) sg
  rw [← h]
  simp [Canon.quotient_trans_symm, Canon.quotient_symm_symm,
    Path.Homotopic.Quotient.trans_assoc]

variable {a₀ x : X} (hx : x ∈ cutSet C.collar) (γ : Path a₀ x)

/-- **A loop of a torus end at the base point of the chamber** is the loop of the component of the
surface, out along the collar. -/
theorem pieceHom_torusEnd (φ : C(A, ↥(piece C x))) (k : C(A, C.surface)) {sg : ℝ}
    (hk : ∀ v, C.collar (k v, sg) = (φ v : X)) {a₁ : A} (p : Path (φ a₁) (pieceBase hx))
    (π : Path x (C.collar (k a₁, sg))) (hπ : ∀ t, π t = (p.symm t : X)) (w : Path a₁ a₁) :
    pieceHom hx γ (fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map φ a₁ (FundamentalGroup.fromPath (qmk w)))) =
      FundamentalGroup.fromPath ((((qmk (γ.trans π)).trans (C.out (k a₁) sg).symm).trans
        (qmk (w.map (f := fun v => (k v : X)) (by fun_prop)))).trans
          ((qmk (γ.trans π)).trans (C.out (k a₁) sg).symm).symm) := by
  rw [trans_out_loop]
  refine congrArg FundamentalGroup.fromPath (a₁ := (pieceHom hx γ _).toPath) ?_
  let P : Path (φ a₁ : X) x := p.map continuous_subtype_val
  let c : Path (φ a₁ : X) (φ a₁) := (w.map φ.continuous).map continuous_subtype_val
  rw [show π = P.symm.cast rfl (hk a₁) from Path.ext (funext hπ),
    show w.map (f := fun v => C.collar (k v, sg))
        (C.isOpenEmbedding.continuous.comp (k.continuous.prodMk continuous_const)) =
      c.cast (hk a₁) (hk a₁) from Path.ext (funext fun t => hk (w t)),
    trans_cast_loop, toPath_pieceHom]
  show (qmk γ).trans ((qmk ((p.symm.trans ((w.map φ.continuous).trans p)).map
    continuous_subtype_val)).trans (qmk γ).symm) = _
  simp [P, c, Path.map_trans, ← Path.map_symm, Canon.quotient_symm_symm,
    Path.Homotopic.Quotient.trans_assoc]

namespace ChamberTree

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam} {W : Type}
  [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)

omit [PathConnectedSpace X] in
/-- **An end over a component that meets a chamber lies in its boundary.** -/
theorem connectedComponentIn_end_subset {x : X} (hx : x ∈ cutSet R.cut.collar) {u : R.cut.surface}
    {sg : ℝ} (hs : sg = 1 ∨ sg = -1) (hu : R.cut.collar (u, sg) ∈ piece R.cut x) :
    R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = sg} ⊆
      Subtype.val '' manifoldBoundary 3 ↥(piece R.cut x) := by
  have hc := R.cut.isOpenEmbedding
  set S := connectedComponentIn R.cut.surface (u : X)
  have hEpre : IsPreconnected (R.cut.collar '' {q | (q.1 : X) ∈ S ∧ q.2 = sg}) := by
    have hS : IsPreconnected {q : R.cut.surface × ℝ | (q.1 : X) ∈ S ∧ q.2 = sg} :=
      ((IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (connectedComponentIn_subset _ _)]
        exact isPreconnected_connectedComponentIn) :
          IsPreconnected (Subtype.val ⁻¹' S : Set R.cut.surface)).prod isPreconnected_singleton)
    exact hS.image _ hc.continuous.continuousOn
  rintro z hz
  have hzQ : z ∈ piece R.cut x := by
    rw [piece, connectedComponentIn_eq hu]
    refine hEpre.subset_connectedComponentIn ⟨(u, sg), ⟨mem_connectedComponentIn u.2, rfl⟩, rfl⟩
      ?_ hz
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨p, hp, e⟩
    rw [hc.injective e] at hp
    rcases hs with h | h <;> subst h <;> linarith [hp.1, hp.2]
  refine ⟨⟨z, hzQ⟩, ?_, rfl⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  refine (NormalSurfaces.TorusUniqueness.manifoldBoundary_piece R.cut.isCompact hc hx).ge
    (.inl ?_)
  obtain ⟨q, ⟨-, hq⟩, hqz⟩ := hz
  exact ⟨q, by simpa [hq] using hs, hqz⟩

omit [PathConnectedSpace X] in
/-- **A boundary torus off the seam is an end over a component of the surface**, read there. -/
theorem exists_torusEnd (hseam : D.seam = manifoldBoundary 3 X) {x : X}
    (hx : x ∈ cutSet R.cut.collar) (φ : C(Circle × Circle, ↥(piece R.cut x))) (hφ : IsEmbedding φ)
    (hφb : range φ ⊆ manifoldBoundary 3 ↥(piece R.cut x))
    (hclopen : ∀ A : Set ↥(piece R.cut x), IsPreconnected A →
      A ⊆ manifoldBoundary 3 ↥(piece R.cut x) → (A ∩ range φ).Nonempty → A ⊆ range φ)
    (hoff : ∀ q, (φ q : X) ∉ D.seam) :
    ∃ (k : C(Circle × Circle, R.cut.surface)) (sg : ℝ), (sg = 1 ∨ sg = -1) ∧
      (∀ v, R.cut.collar (k v, sg) = (φ v : X)) ∧ IsEmbedding (fun v => (k v : X)) ∧
      (∀ v, (k v : X) ∉ D.seam) ∧
      range (fun v => (k v : X)) = connectedComponentIn R.cut.surface (k (1, 1)) ∧
      Subtype.val '' range φ = R.cut.collar ''
        {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface (k (1, 1)) ∧ q.2 = sg} := by
  have hc := R.cut.isOpenEmbedding
  set B := manifoldBoundary 3 ↥(piece R.cut x)
  have h11 : φ (1, 1) ∈ B := hφb (mem_range_self _)
  have hK : connectedComponentIn B (φ (1, 1)) = range φ :=
    Subset.antisymm (hclopen _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨_, mem_connectedComponentIn h11, mem_range_self _⟩)
      ((isPreconnected_range φ.continuous).subset_connectedComponentIn (mem_range_self _) hφb)
  rcases R.meets_seam_or_torusEnd hseam hx h11 with
    ⟨z, hz, hzs⟩ | ⟨u, ε, hε, hu, hdisj, himg, -⟩
  · rw [hK] at hz
    obtain ⟨v, rfl⟩ := hz
    exact absurd hzs (hoff v)
  rw [hK] at himg
  have hv : ∀ v, ∃ q : R.cut.surface × ℝ,
      ((q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = ε) ∧
        R.cut.collar q = (φ v : X) := fun v =>
    himg.le ⟨φ v, mem_range_self _, rfl⟩
  choose F hF hFe using hv
  have hFc : Continuous F := hc.isEmbedding.continuous_iff.2 (by
    rw [show R.cut.collar ∘ F = fun v => (φ v : X) from funext hFe]
    exact continuous_subtype_val.comp φ.continuous)
  let k : C(Circle × Circle, R.cut.surface) := ⟨fun v => (F v).1, continuous_fst.comp hFc⟩
  have hk : ∀ v, R.cut.collar (k v, ε) = (φ v : X) := fun v =>
    (congrArg R.cut.collar (Prod.ext rfl (hF v).2.symm : (k v, ε) = F v)).trans (hFe v)
  have hinj : Injective fun v => (k v : X) := fun v v' h => hφ.injective (Subtype.ext (by
    rw [← hk v, ← hk v', show k v = k v' from Subtype.ext h]))
  have hu' : connectedComponentIn R.cut.surface (k (1, 1)) =
      connectedComponentIn R.cut.surface u := (connectedComponentIn_eq (hF (1, 1)).1).symm
  refine ⟨k, ε, hε, hk, (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding,
    fun v => disjoint_left.1 hdisj (hF v).1, ?_, by rw [hu']; exact himg⟩
  rw [hu']
  refine Subset.antisymm (range_subset_iff.2 fun v => (hF v).1) fun s hs => ?_
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := himg.ge
    ⟨(⟨s, connectedComponentIn_subset _ _ hs⟩, ε), ⟨hs, rfl⟩, rfl⟩
  exact ⟨v, congrArg (fun q : R.cut.surface × ℝ => (q.1 : X))
    (hc.injective ((hk v).trans hv))⟩

variable [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [ConnectedSpace M]

omit [PathConnectedSpace X] [SecondCountableTopology M] [CompactSpace M] in
/-- **A boundary torus off the seam is the wall to a neighbour**: of the group of the chamber its
group is what fixes the neighbour. -/
theorem exists_offSeamTorus {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) {x : X} (hx : x ∈ cutSet R.cut.collar)
    (γ : Path (a₀ : X) x) {ι : Type*}
    (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
    (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
    (hinj : Injective (chamberMap hx γ a δ))
    (hfix : ∀ z, chamberMap hx γ a δ z • R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = R.region (D.copyPiece a₀
      (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ))))
    (φ : C(Circle × Circle, ↥(piece R.cut x))) (hφ : IsEmbedding φ)
    (hφb : range φ ⊆ manifoldBoundary 3 ↥(piece R.cut x))
    (hclopen : ∀ A : Set ↥(piece R.cut x), IsPreconnected A →
      A ⊆ manifoldBoundary 3 ↥(piece R.cut x) → (A ∩ range φ).Nonempty → A ⊆ range φ)
    (hoff : ∀ q, (φ q : X) ∉ D.seam) (p : Path (φ (1, 1)) (pieceBase hx)) :
    ∃ (u : R.cut.surface) (sg : ℝ) (hs : sg = 1 ∨ sg = -1) (π : Path x (R.cut.collar (u, sg))),
      (∀ t, π t ∈ piece R.cut x) ∧
      Subtype.val '' range φ =
        R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = sg} ∧
      T.Adj (R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
          Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)))
        (R.wallNeighbour hs u (γ.trans π)) ∧
      ∀ z, chamberMap hx γ a δ z • R.wallNeighbour hs u (γ.trans π) =
          R.wallNeighbour hs u (γ.trans π) ↔
        ∃ g ∈ (FundamentalGroup.map φ (1, 1)).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom, z = MirrorGroup.incl _ g := by
  obtain ⟨k, sg, hs, hk, hke, hkoff, hkr, himg⟩ := R.exists_torusEnd hseam hx φ hφ hφb hclopen hoff
  let h : C(Circle × Circle, X) := ⟨fun v => (k v : X), by fun_prop⟩
  let π : Path x (R.cut.collar (k (1, 1), sg)) :=
    (p.symm.map continuous_subtype_val).cast rfl (hk (1, 1))
  obtain ⟨hadj, hiff⟩ := R.torusWall_iff hC₀ hx γ h hke (fun v => (k v).2) hkoff hkr hs π
    fun t => (p.symm t).2
  refine ⟨k (1, 1), sg, hs, π, fun t => (p.symm t).2, himg, hadj,
    fun z => (hiff _ (hfix z)).trans ?_⟩
  have key : ∀ w : Path ((1, 1) : Circle × Circle) (1, 1),
      chamberMap hx γ a δ (MirrorGroup.incl _ (fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map φ (1, 1) (FundamentalGroup.fromPath (qmk w))))) =
      SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X)
        (FundamentalGroup.fromPath ((((qmk (γ.trans π)).trans (R.cut.out (k (1, 1)) sg).symm).trans
          (qmk (w.map h.continuous))).trans
            ((qmk (γ.trans π)).trans (R.cut.out (k (1, 1)) sg).symm).symm))) := fun w => by
    rw [chamberMap_incl, pieceHom_torusEnd hx γ φ k hk p π (fun t => rfl) w]
  constructor
  · rintro ⟨l, hl, he⟩
    let e := hke.toHomeomorph
    let f : I → Circle × Circle := fun t => e.symm ⟨l t, hl t⟩
    have hf : ∀ t, (k (f t) : X) = l t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
    let w : Path ((1, 1) : Circle × Circle) (1, 1) := ⟨⟨f, e.symm.continuous.comp
      (l.continuous.subtype_mk _)⟩, hke.injective ((hf 0).trans l.source),
      hke.injective ((hf 1).trans l.target)⟩
    refine ⟨_, Subgroup.mem_map_of_mem _ ⟨FundamentalGroup.fromPath (qmk w), rfl⟩, hinj ?_⟩
    rw [he, show l = w.map h.continuous from Path.ext (funext fun t => (hf t).symm)]
    exact (key w).symm
  · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w, FundamentalGroup.fromPath (qmk w) = v :=
      (Path.Homotopic.Quotient.mk_surjective v.toPath).imp fun w hw =>
        congrArg FundamentalGroup.fromPath hw
    exact ⟨w.map h.continuous, fun t => mem_range_self _, key w⟩

end ChamberTree

end LowDimensionalTopology.Chambers

end
