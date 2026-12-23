import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapBall
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Discs on the edge of a piece

The edge is a surface without boundary. A copy of the sphere in the edge of a taut piece is all
of it, and the piece then is a ball. A disc in one part of the edge, whose rim consists of
sutures, is cut off in that part by a neighbourhood in the manifold.

## Main results

* `Canon.Sutured.Piece.hasPlaneCharts_edge`
* `Canon.Sutured.Piece.IsTaut.eq_edge_of_sphere`, `Canon.Sutured.Piece.IsTaut.sphereFree_anti`
* `Canon.Sutured.Piece.exists_nhds_part_subset_disc`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] (P : Piece N)

omit [T2Space N] in
/-- The edge has plane charts. -/
theorem hasPlaneCharts_edge : HasPlaneCharts P.edge := by
  obtain ⟨cs, -⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  exact hasPlaneCharts_of_chartedSpace_euclidean (M := {x // P.height x = 0})

/-- A sphere component of a part of the edge of a taut piece is the whole edge: the piece is then
a ball. -/
theorem IsTaut.eq_edge_of_sphere [SigmaCompactSpace N] {P : Piece N} (hP : P.IsTaut) {X : Set N}
    (hX : X ⊆ P.edge) {q : N} (hq : q ∈ X) (hs : Nonempty (connectedComponentIn X q ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    connectedComponentIn X q = P.edge := by
  obtain ⟨e⟩ := hs
  set C := connectedComponentIn X q
  have hC : C ⊆ P.edge := (connectedComponentIn_subset X q).trans hX
  have : CompactSpace C := e.symm.compactSpace
  have hCcl : IsClosed C := (isCompact_iff_compactSpace.2 this).isClosed
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (isOpen_of_homeomorph_sphere P.hasPlaneCharts_edge (S := Subtype.val ⁻¹' C)
      (({ toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, hC y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } : ↥(Subtype.val ⁻¹' C : Set P.edge) ≃ₜ C).trans e))
  have hCE : ∀ y ∈ P.edge, y ∈ C ↔ y ∈ O := fun y hy =>
    (Set.ext_iff.1 hOe ⟨y, hy⟩).symm
  have hqC : q ∈ C := mem_connectedComponentIn hq
  have hcomp : connectedComponentIn P.edge q = C := by
    refine Subset.antisymm (fun y hy => by_contra fun hyC => ?_)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hqC hC)
    obtain ⟨z, hz, hzO, hzC⟩ := isPreconnected_connectedComponentIn O Cᶜ hO hCcl.isOpen_compl
      (fun z hz => (em (z ∈ C)).imp
        (fun h => (hCE z (connectedComponentIn_subset _ _ hz)).1 h) id)
      ⟨q, mem_connectedComponentIn (hX hq), (hCE q (hX hq)).1 hqC⟩ ⟨y, hy, hyC⟩
    exact hzC ((hCE z (connectedComponentIn_subset _ _ hz)).2 hzO)
  -- the piece is a ball, whose boundary is connected
  obtain ⟨b⟩ := P.isCompactSide.nonempty_homeomorph_closedBall hP.spheresBoundBalls
    (show P.height q = 0 from hX hq)
    ⟨(Homeomorph.setCongr hcomp).trans e⟩
  obtain ⟨_, -, -, hbd, -⟩ := P.isCompactSide.exists_sideManifold
  have hside : connectedComponentIn {y | 0 ≤ P.height y} q = {y | 0 ≤ P.height y} :=
    (connectedComponentIn_subset _ _).antisymm
      (P.isConnected.isPreconnected.subset_connectedComponentIn
        (show P.height q = 0 from hX hq).ge subset_rfl)
  let b' : {y // 0 ≤ P.height y} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr hside.symm).trans b
  have hbd' : ∀ y : {y // 0 ≤ P.height y}, P.height y = 0 ↔ ‖(b' y).1‖ = 1 := fun y => by
    rw [← mem_manifoldBoundary_closedBall_iff (x := b' y), ← image_manifoldBoundary b',
      b'.injective.mem_set_image, hbd]
    rfl
  have hedge : P.edge = (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (b'.symm ⟨v, sphere_subset_closedBall v.2⟩ : N)) '' univ := by
    ext y
    constructor
    · intro hy
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 ((hbd' ⟨y, (show P.height y = 0 from hy).ge⟩).1 hy)⟩,
        trivial, ?_⟩
      simp
    · rintro ⟨v, -, rfl⟩
      exact (hbd' _).2 (by simp [mem_sphere_zero_iff_norm.1 v.2])
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  have hconn : IsPreconnected P.edge :=
    hedge ▸ isPreconnected_univ.image _ (Continuous.continuousOn (by fun_prop))
  rw [← hcomp]
  exact (connectedComponentIn_subset _ _).antisymm
    (hconn.subset_connectedComponentIn (hX hq) subset_rfl)

/-- On a taut piece a smaller part of the edge has no sphere component if a larger one has none. -/
theorem IsTaut.sphereFree_anti [SigmaCompactSpace N] {P : Piece N} (hP : P.IsTaut) {A B : Set N}
    (hAB : A ⊆ B) (hB : B ⊆ P.edge) (h : SphereFree B) : SphereFree A := fun x hx => ⟨fun φ => by
  have heq := hP.eq_edge_of_sphere (hAB.trans hB) hx ⟨φ⟩
  obtain rfl : A = B := hAB.antisymm fun y hy => connectedComponentIn_subset A x (heq.ge (hB hy))
  exact (h x hx).false φ⟩

omit [T2Space N] in
/-- Near a point of a suture the part of the edge of one sign is the closure of a connected set
off the sutures. -/
theorem exists_nhds_isPreconnected_part [SigmaCompactSpace N] {a : ℝ} (ha : |a| = 1) {x : N}
    (hx : x ∈ P.sutures) :
    ∃ U ∈ 𝓝 x, ∃ S ⊆ P.edge, IsPreconnected S ∧ (∀ y ∈ S, 0 < a * P.sign y) ∧
      (∀ y ∈ U, P.height y = 0 → 0 < a * P.sign y → y ∈ S) ∧
      (∀ y ∈ U, P.height y = 0 → 0 ≤ a * P.sign y → y ∈ closure S) := by
  obtain ⟨e, hxe, he⟩ := exists_submersionChart (k := 1)
    (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign)
    (P.transverse x hx.1 (by rw [hx.2, abs_zero]; exact zero_le_one)) (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
  set B := ball (e x) ρ
  let L : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) := {p | p.1.1 = 0 ∧ 0 < a * p.1.2}
  have hconv : Convex ℝ L := fun p hp q hq s t hs ht hst => by
    refine ⟨by simp [hp.1, hq.1], ?_⟩
    show 0 < a * (s * p.1.2 + t * q.1.2)
    rcases hs.lt_or_eq with hs' | hs'
    · nlinarith [mul_pos hs' hp.2, mul_nonneg ht hq.2.le]
    · obtain rfl : t = 1 := by linarith
      simpa [← hs'] using hq.2
  have hS : ∀ y ∈ e.symm '' (B ∩ L), P.height y = 0 ∧ 0 < a * P.sign y := by
    rintro _ ⟨p, hp, rfl⟩
    have h := he _ (e.map_target (hball hp.1))
    rw [e.right_inv (hball hp.1)] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine ⟨h1.symm.trans hp.2.1, ?_⟩
    have h3 := hp.2.2
    rw [h2] at h3
    exact h3
  refine ⟨e.source ∩ e ⁻¹' B, inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe).preimage_mem_nhds (ball_mem_nhds _ hρ)), e.symm '' (B ∩ L),
    fun y hy => (hS y hy).1, (((convex_ball _ _).inter hconv).isPreconnected).image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hball)), fun y hy => (hS y hy).2, ?_, ?_⟩
  · rintro y ⟨hye, hyB⟩ h0 hs
    exact ⟨e y, ⟨hyB, by rw [mem_ofPred_eq, he y hye]; exact ⟨h0, hs⟩⟩, e.left_inv hye⟩
  · rintro y ⟨hye, hyB⟩ h0 hs
    have hcl : e y ∈ closure (B ∩ L) := by
      let γ : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun t => e y + t • ((0, a), 0)
      have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (e y)) := by
        have hc : Continuous γ := by fun_prop
        simpa [γ, ← Prod.zero_eq_mk] using
          ((hc.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
      refine mem_closure_of_tendsto hγ ?_
      filter_upwards [hγ.eventually (isOpen_ball.mem_nhds hyB), self_mem_nhdsWithin]
        with t htB (ht : 0 < t)
      have ha2 : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
      refine ⟨htB, by simp [γ, he y hye, h0], ?_⟩
      show 0 < a * (γ t).1.2
      simp only [γ, he y hye, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero]
      nlinarith
    rw [← e.left_inv hye]
    exact mem_closure_image (e.continuousAt_symm (e.map_source hye)) hcl

/-- A disc in the part of the edge of one sign, with rim in the sutures and inside off them, is cut
off in that part by a neighbourhood. -/
theorem exists_nhds_part_subset_disc [SigmaCompactSpace N] {a : ℝ} (ha : |a| = 1) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
    (hfE : MapsTo f (closedBall 0 1) P.edge) (hrim : MapsTo f (sphere 0 1) P.sutures)
    (hin : ∀ z ∈ ball (0 : ℂ) 1, 0 < a * P.sign (f z)) :
    ∃ W, IsOpen W ∧ f '' closedBall 0 1 ⊆ W ∧
      ∀ y ∈ W, P.height y = 0 → 0 ≤ a * P.sign y → y ∈ f '' closedBall 0 1 := by
  set K := f '' closedBall (0 : ℂ) 1
  have hKc : IsClosed K := ((isCompact_closedBall 0 1).image_of_continuousOn hf).isClosed
  have hd : IsDiscMap f := ⟨hf, hi⟩
  obtain ⟨O, hO, hOeq⟩ := hd.exists_isOpen_inter_eq P.hasPlaneCharts_edge hfE
  suffices h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P.height y = 0 → 0 ≤ a * P.sign y → y ∈ K from
    ⟨interior {y | P.height y = 0 → 0 ≤ a * P.sign y → y ∈ K}, isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.2 (h x hx), fun y hy => interior_subset hy⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
  · filter_upwards [hO.mem_nhds (hOeq.ge (mem_image_of_mem f (mem_ball_zero_iff.2 hz1))).2]
      with y hy h0 _
    exact image_mono ball_subset_closedBall (hOeq.le ⟨h0, hy⟩)
  have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz1
  obtain ⟨U, hU, S, hSE, hS, hSpos, hSU, hScl⟩ :=
    P.exists_nhds_isPreconnected_part ha (hrim hzs)
  -- the part near the rim meets the inside of the disc
  have hmeet : (S ∩ f '' ball 0 1).Nonempty := by
    have hcl : f z ∈ closure (f '' ball 0 1) :=
      ((hf z hz).mono ball_subset_closedBall).mem_closure_image
        (by rw [closure_ball _ one_ne_zero]; exact hz)
    obtain ⟨y, hyU, w, hw, rfl⟩ := mem_closure_iff_nhds.1 hcl U hU
    exact ⟨f w, hSU _ hyU (hfE (ball_subset_closedBall hw)) (hin w hw), w, hw, rfl⟩
  have hsub : S ⊆ f '' ball 0 1 := by
    refine (hd.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hfE hS hSE
      (disjoint_left.2 fun w hw ⟨v, hv, he⟩ => ?_)).resolve_right fun h => ?_
    · have h0 := hSpos w hw
      rw [← he, (hrim hv).2, mul_zero] at h0
      exact lt_irrefl _ h0
    · obtain ⟨w, hwS, hwb⟩ := hmeet
      exact disjoint_left.1 h hwS (image_mono ball_subset_closedBall hwb)
  filter_upwards [hU] with y hy h0 hs
  exact hKc.closure_subset_iff.2 (hsub.trans (image_mono ball_subset_closedBall)) (hScl y hy h0 hs)

end Canon.Sutured.Piece

end
