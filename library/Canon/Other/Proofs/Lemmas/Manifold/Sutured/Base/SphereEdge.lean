import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Topology.DiscReplacement

/-!
# The filling of a piece without classes off the filled sutures is a ball

Were no component of the edge of an irreducible filling a sphere, then by half lives, half dies a
map of the filling to the circle would have no lift. Restricted to the piece it has lifts on the
filled sutures, which bound discs in the handles, so it is a class off the filled sutures. So an
edge component is a sphere, the filling is a ball and its edge is that sphere.

## Main results

* `Canon.Sutured.Piece.nonempty_edge_homeomorph_sphere`
* `Canon.Sutured.IsFilling.nonempty_edge_homeomorph_sphere`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- A piece in which spheres bound balls, with a sphere component in its edge, has that sphere as
its edge. -/
theorem Piece.nonempty_edge_homeomorph_sphere
    (hb : Chartwise.SpheresBoundBalls {y | 0 < Q.height y}) {x : M} (hx : x ∈ Q.edge)
    (hs : Nonempty (connectedComponentIn Q.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (Q.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := Q.isCompactSide.nonempty_homeomorph_closedBall hb (show Q.height x = 0 from hx) hs
  have hxs : x ∈ Q.side := (show Q.height x = 0 from hx).ge
  have hside : connectedComponentIn {y | 0 ≤ Q.height y} x = {y | 0 ≤ Q.height y} :=
    (connectedComponentIn_subset _ _).antisymm
      (Q.isConnected.isPreconnected.subset_connectedComponentIn hxs subset_rfl)
  let q : {y // 0 ≤ Q.height y} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (Homeomorph.setCongr hside.symm).trans e
  obtain ⟨cs, -, -, hbd, -⟩ := Q.isCompactSide.exists_sideManifold
  let := cs
  have himg := image_manifoldBoundary (n := 3) q
  rw [hbd] at himg
  let ed : {y : {y // 0 ≤ Q.height y} | Q.height y = 0} ≃ₜ Q.edge :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, (show Q.height y = 0 from y.2).ge⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨ed.symm.trans ((q.image _).trans ((Homeomorph.setCongr himg).trans
    { toFun := fun w => ⟨w.1.1,
        mem_sphere_zero_iff_norm.2 (mem_manifoldBoundary_closedBall_iff.1 w.2)⟩
      invFun := fun w => ⟨⟨w.1, sphere_subset_closedBall w.2⟩,
        mem_manifoldBoundary_closedBall_iff.2 (mem_sphere_zero_iff_norm.1 w.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }))⟩

omit [T2Space N] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A filling with a filled suture has an edge. -/
theorem IsFilling.nonempty_edge (hQ : IsFilling ι γ P Q) (hne : P.filled.Nonempty) :
    Q.edge.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, η, c, fp, fm, k, hloc, -⟩ := hQ.exists_handles
  exact ⟨_, ((hloc x hx).2.1.cap_pos.2.2.1 (mem_ball_self one_pos)).1⟩

omit [T2Space N] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A map to the circle on a filling has a lift on the filled sutures: they bound discs. -/
theorem IsFilling.hasLiftOn_filled (hQ : IsFilling ι γ P Q) {g : M → Circle}
    (hg : ContinuousOn g Q.side) : HasLiftOn (g ∘ ι) P.filled := by
  classical
  obtain ⟨e, η, c, fp, fm, k, hloc, hconst, -⟩ := hQ.exists_handles
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  have hfs : P.filled ⊆ P.side := fun y hy => (show P.height y = 0 from (P.filled_subset hy).1).ge
  let D : (ℂ × ℝ → M) → Set M := fun E => (fun z => E (z, 0)) '' closedBall (0 : ℂ) 1
  let L : (ℂ × ℝ → M) → M → ℝ := fun E => if h : ∃ θ : M → ℝ, ContinuousOn θ (D E) ∧
    ∀ y ∈ D E, Circle.exp (θ y) = g y then h.choose else 0
  have hL : ∀ x ∈ P.filled, ContinuousOn (L (e x)) (D (e x)) ∧
      (∀ y ∈ D (e x), Circle.exp (L (e x) y) = g y) ∧
      ι '' connectedComponentIn P.filled x ⊆ D (e x) := fun x hx => by
    have he := (hloc x hx).1
    have h0 : (0 : ℝ) ∈ Ioo (-η x) (η x) := ⟨neg_neg_of_pos he.pos, he.pos⟩
    have hslab : ∀ z ∈ closedBall (0 : ℂ) 1, ((z, (0 : ℝ)) : ℂ × ℝ) ∈ handleSlab (η x) :=
      fun z hz => ⟨closedBall_subset_ball one_lt_two hz, h0⟩
    have hex : ∃ θ : M → ℝ, ContinuousOn θ (D (e x)) ∧
        ∀ y ∈ D (e x), Circle.exp (θ y) = g y :=
          exists_circleLift_of_cell (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall _ _)
      (nonempty_closedBall.2 zero_le_one)
      (j := fun z => e x (z, 0)) (he.contMDiffOn.continuousOn.comp (by fun_prop) hslab)
      (fun a ha b hb hab => congrArg Prod.fst (injOn_iff_injective.2
        he.isOpenEmbedding.injective (hslab a ha) (hslab b hb) hab))
      (g := g) (hg.mono (image_subset_iff.2 fun z hz =>
        (show 0 < Q.height _ from he.mapsTo ⟨hz, h0⟩).le))
    simp only [L, dif_pos hex]
    refine ⟨hex.choose_spec.1, hex.choose_spec.2, ?_⟩
    rw [← he.circle]
    rintro _ ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
    exact ⟨z, sphere_subset_closedBall hz, rfl⟩
  refine ⟨fun y => L (e y) (ι y), fun y hy => ?_, fun y hy =>
    (hL y hy).2.1 _ ((hL y hy).2.2 (mem_image_of_mem ι (mem_connectedComponentIn hy)))⟩
  -- the component is relatively open, by the band
  have hnhds : ∀ᶠ z in 𝓝[P.filled] y, z ∈ connectedComponentIn P.filled y := by
    have hc := (hloc y hy).2.1
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 hc.isOpen
    have hyc : y ∈ c y '' (univ ×ˢ Ioo (-2) 2) := by
      obtain ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, hzt⟩ := hc.zero.ge (mem_connectedComponentIn hy)
      exact ⟨(z, 0), ⟨trivial, by norm_num⟩, hzt⟩
    have hyO : y ∈ O :=
      (Set.ext_iff.1 hOc ⟨y, (P.filled_subset hy).1⟩).2 hyc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO), self_mem_nhdsWithin]
      with z hz hzF
    obtain ⟨⟨w, t⟩, ⟨-, ht⟩, hwt⟩ := (Set.ext_iff.1 hOc ⟨z, (P.filled_subset hzF).1⟩).1 hz
    obtain rfl : t = 0 := (hc.sign w t (Ioo_subset_Icc_self ht)).2.1
      ((congrArg P.sign hwt).trans (P.filled_subset hzF).2)
    exact hc.zero.le ⟨(w, 0), ⟨trivial, rfl⟩, hwt⟩
  have hcont : ContinuousWithinAt (fun z => L (e y) (ι z)) (connectedComponentIn P.filled y) y :=
    ((hL y hy).1.comp (hιc.mono ((connectedComponentIn_subset _ _).trans hfs))
      (mapsTo_iff_image_subset.2 (hL y hy).2.2)) y (mem_connectedComponentIn hy)
  refine ((hcont.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_ rfl)
  filter_upwards [hnhds] with z hz
  rw [(hconst y hy z hz).1]

omit [T2Space N] in
/-- Without a class off the filled sutures, the edge of an irreducible filling is a sphere. -/
theorem IsFilling.nonempty_edge_homeomorph_sphere (o : ManifoldOrientation (𝓡 3) M)
    (hQ : IsFilling ι γ P Q) (hne : P.filled.Nonempty) (hc : ¬ HasClassOffFilled P)
    (hb : Chartwise.SpheresBoundBalls {y | 0 < Q.height y}) :
    Nonempty (Q.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  by_contra hno
  obtain ⟨g, hg, hgl⟩ := Q.isCompactSide.exists_circleMap_no_lift_edge o Q.isConnected
    (hQ.nonempty_edge hne) fun x hx =>
      ⟨fun f => hno (Piece.nonempty_edge_homeomorph_sphere hb hx ⟨f⟩)⟩
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  refine hc ⟨g ∘ ι, hg.comp hιc (mapsTo_iff_image_subset.2 hQ.subset), hQ.hasLiftOn_filled hg,
    fun ⟨θ, hθ, hθg⟩ => hgl ?_⟩
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  have hιi : InjOn ι P.side := fun a ha b hb hab =>
    congrArg Subtype.val (hιe.injective (a₁ := ⟨a, hPU ha⟩) (a₂ := ⟨b, hPU hb⟩) hab)
  have hinv : ContinuousOn (invFunOn ι P.side) (ι '' P.side) := by
    have := isCompact_iff_compactSpace.1 P.isCompact_side
    let j : P.side → M := fun x => ι x
    have hj : IsClosedEmbedding j :=
      (continuousOn_iff_continuous_domRestrict.1 hιc).isClosedEmbedding
        fun a b hab => Subtype.ext (hιi a.2 b.2 hab)
    rw [show ι '' P.side = range j from image_eq_range ι P.side,
      continuousOn_iff_continuous_domRestrict, ← hj.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact continuous_subtype_val.congr fun x => (hιi.leftInvOn_invFunOn x.2).symm
  obtain ⟨Θ, hΘ, hΘg⟩ := hQ.hasLiftOn hg
    ⟨θ ∘ invFunOn ι P.side, hθ.comp hinv (fun y hy => invFunOn_mem hy), fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      rw [comp_apply, hιi.leftInvOn_invFunOn hx]
      exact hθg x hx⟩
  exact ⟨Θ, hΘ.mono fun y (hy : Q.height y = 0) => hy.ge, fun y hy => hΘg y hy.ge⟩

end Canon.Sutured

end
