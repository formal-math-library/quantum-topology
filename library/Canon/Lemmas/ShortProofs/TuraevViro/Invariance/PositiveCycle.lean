/-
The local class of a simplex with a positive ordering over a map.
-/
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle

/-!
# Positive orderings over a map

Let `π : M → X` be a map of an oriented manifold to a triangulated space and let an ordering of a
top simplex be positive over `π`.  The inner points of the simplex come from one open subset of
`M`, where a chain representing the orientation is sent to a chain that is, near the point, the
simplex with the sign of the ordering.

## Main results

* `ShortProofs.TVInvariance.exists_isLocalCycleAt_push`
-/

open Set Filter Module AlgebraicTopology TopologicalSpace TriangulationB
open ShortProofs.TVClosedValues
open scoped Manifold Topology

noncomputable section

namespace ShortProofs.TVInvariance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- A top simplex with an ordering that is positive over `f` is, near each inner point and with
the sign of the ordering, the image of a chain representing the orientation. -/
theorem exists_isLocalCycleAt_push {o : Manifold.Orientation I M} {n : ℕ} [NeZero n]
    (hn : finrank ℝ E = n) (f : C(M, X)) (U : Opens M) [BoundarylessManifold I U]
    (s : T.Simplex n) (π : Equiv.Perm (Fin (n + 1)))
    (hU : ∀ (y : M) (b : stdSimplex ℝ (Fin (n + 1))), (∀ i, 0 < b i) → f y = s.toSingular b →
      y ∈ U)
    (h : T.IsPositiveOrderingOver o f (s.vertex ∘ π)) (t : openSimplex n) :
    ∃ (y : U) (z : singularChain U n), f y = s.toSingular (stdSimplex.map π (barycentric t)) ∧
      Manifold.IsLocalCycleAt (o.restrictOpens U) z y ∧
      HomologousRel {f y}ᶜ
        (singularChainPush n (f.comp ⟨Subtype.val, continuous_subtype_val⟩) z)
        (Finsupp.single s.toSSet ((Equiv.Perm.sign π : ℤˣ) : ℤ)) := by
  classical
  obtain ⟨-, hs, F, hF, hpres⟩ := h
  -- the parametrisation lies over the simplex
  have hFs : ∀ u : openSimplex n, f (F u) = s.toSingular (stdSimplex.map π (barycentric u)) := by
    intro u
    refine (hF u).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
    exact congrArg (fun x : stdSimplex ℝ (Fin T.numVertices) => (x : Fin T.numVertices → ℝ))
      (stdSimplex.map_comp_apply _ _ _).symm
  have hpos : ∀ (u : openSimplex n) i, 0 < stdSimplex.map π (barycentric u) i := fun u i => by
    rw [map_perm_apply]
    exact barycentric_pos u _
  have hFU : ∀ u, F u ∈ U := fun u => hU _ _ (hpos u) (hFs u)
  -- the parametrisation on the open simplex, extended as a map on all of `ℝⁿ`
  let D : Set (EuclideanSpace ℝ (Fin n)) := openSimplex n
  let g : EuclideanSpace ℝ (Fin n) → U := fun c =>
    if hc : c ∈ D then ⟨F ⟨c, hc⟩, hFU _⟩ else ⟨F t, hFU t⟩
  have hgF : ∀ c (hc : c ∈ D), g c = ⟨F ⟨c, hc⟩, hFU _⟩ := fun c hc => dif_pos hc
  have hFd : ∀ u, MDifferentiableAt (𝓡 n) I F u := fun u => by
    obtain ⟨A, hA, -⟩ := hpres u
    by_contra hnd
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    exact hv (A.injective ((hA v).trans ((DFunLike.congr_fun
      (mfderiv_zero_of_not_mdifferentiableAt hnd) v).trans (map_zero A).symm)))
  have hg : ContinuousOn g D := continuousOn_iff_continuous_domRestrict.2 <| by
    have hc : Continuous fun u : openSimplex n => (⟨F u, hFU u⟩ : U) :=
      (continuous_iff_continuousAt.2 fun u => (hFd u).continuousAt).subtype_mk _
    exact hc.congr fun c => (hgF c c.2).symm
  have hgt : g t.1 = ⟨F t, hFU t⟩ := hgF _ t.2
  -- its derivative
  obtain ⟨A, hA, hAo⟩ := hpres t
  let A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := A
  have hAE : ∀ v, A' v = mfderiv (𝓡 n) I F t v := hA
  have hL : HasFDerivAt (fun c => extChartAt I (g t.1) (g c))
      ((A'.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] E) t.1 := by
    have hL' : ((A'.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] E) = mfderiv (𝓡 n) I F t :=
      ContinuousLinearMap.ext hAE
    have hx : extChartAt (𝓡 n) t t = (t : EuclideanSpace ℝ (Fin n)) := rfl
    have h : HasFDerivAt (writtenInExtChartAt (𝓡 n) I t F)
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] E from mfderiv (𝓡 n) I F t)
        (t : EuclideanSpace ℝ (Fin n)) :=
      hx ▸ (hFd t).hasMFDerivAt.2.hasFDerivAt (by
        rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
    rw [hL']
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(openSimplex n).isOpen.mem_nhds t.2,
      Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓡 n) (openSimplex n) t] with c hc hsym
    have hsymm : ((extChartAt (𝓡 n) t).symm c : EuclideanSpace ℝ (Fin n)) = c := by
      rw [hsym]
      rfl
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [Manifold.extChartAt_opens_apply, hgt, hgF c hc]
    exact congrArg (fun u => extChartAt I (F t) (F u))
      (Subtype.ext hsymm.symm : (⟨c, hc⟩ : openSimplex n) = (extChartAt (𝓡 n) t).symm c)
  have hinj : ∀ c ∈ D, g c = g t.1 → c = t.1 := by
    intro c hc he
    rw [hgt, hgF c hc] at he
    have h1 := congrArg (fun y : U => f y) he
    simp only [hFs] at h1
    have h2 := s.isEmbedding_toSingular.injective h1
    refine PiLp.ext fun i => ?_
    have h3 := congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => y (π i.succ)) h2
    simp only [map_perm_apply, Equiv.symm_apply_apply] at h3
    exact h3
  -- the simplex shrunk by half towards the point
  let a : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k =>
    t.1 + (1 / 2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) (permVertex π k - t.1)
  have haff : ∀ (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin n),
      SingularSimplex.affine a x i = (1 / 2) * t.1 i + (1 / 2) * x (π i.succ) := fun x i => by
    rw [Manifold.affine_add_smul_map_sub]
    simp [SingularSimplex.affine_apply, Finset.sum_apply]
    ring
  have hsumx : ∀ x : stdSimplex ℝ (Fin (n + 1)),
      x (π 0) + ∑ i : Fin n, x (π i.succ) = 1 := fun x => by
    rw [← Fin.sum_univ_succ (fun j => x (π j)), Equiv.sum_comp π fun j => x j]
    exact stdSimplex.sum_eq_one x
  have haD : ∀ x, SingularSimplex.affine a x ∈ D := fun x => by
    refine ⟨fun i => ?_, ?_⟩
    · rw [haff]
      linarith [t.2.1 i, stdSimplex.zero_le x (π i.succ)]
    · simp only [haff, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [t.2.2, hsumx x, stdSimplex.zero_le x (π 0)]
  -- the segments towards the point
  let x₀ : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.map π (barycentric t)
  let G : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, stdSimplex ℝ (Fin (n + 1))) :=
    ⟨fun p => ⟨((p.2 : ℝ) / 2) • (x₀ : Fin (n + 1) → ℝ) +
        (1 - (p.2 : ℝ) / 2) • (p.1 : Fin (n + 1) → ℝ),
      convex_stdSimplex ℝ _ x₀.2 p.1.2 (by linarith [p.2.2.1]) (by linarith [p.2.2.2]) (by ring)⟩,
      by fun_prop⟩
  have hG : ∀ x, s.toSingular (G (x, 1)) =
      f (g (SingularSimplex.affine a x)).1 := fun x => by
    rw [hgF _ (haD x), hFs]
    refine congrArg s.toSingular (Subtype.ext (funext fun j => ?_))
    obtain ⟨k, rfl⟩ := π.surjective j
    show ((1 : unitInterval) : ℝ) / 2 * x₀ (π k) + (1 - ((1 : unitInterval) : ℝ) / 2) * x (π k) =
      stdSimplex.map π (barycentric ⟨_, haD x⟩) (π k)
    simp only [x₀, map_perm_apply, Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun i => ?_) k
    · show _ * (1 - ∑ i, t.1 i) + _ = 1 - ∑ i, SingularSimplex.affine a x i
      simp only [haff, Finset.sum_add_distrib, ← Finset.mul_sum, Set.Icc.coe_one]
      linarith [hsumx x]
    · show _ * t.1 i + _ = SingularSimplex.affine a x i
      rw [haff, Set.Icc.coe_one]
      ring
  -- the frame and its sign
  obtain ⟨bE, hbE, hor⟩ := exists_frame_orientation hn π A' (o.toFun (F t)) hAo
  let R : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E (1 / 2) (by norm_num)
  have : FiniteDimensional ℝ E := Module.Finite.of_basis bE
  have hRo : ∀ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      _root_.Orientation.map _ R w = w := fun w => by
    refine (_root_.Orientation.map_eq_iff_det_pos w R (Fintype.card_fin _)).2 ?_
    rw [show R.toLinearMap = (1 / 2 : ℝ) • LinearMap.id from LinearMap.ext fun v => rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  let y : U := ⟨F t, hFU t⟩
  have hloc : Manifold.IsLocalCycleAt (o.restrictOpens U)
      (Finsupp.single (affineSimplexOn hg a haD) ((Equiv.Perm.sign π : ℤˣ) : ℤ)) y := by
    refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq hn hg
      ((openSimplex n).isOpen.mem_nhds t.2) hgt BoundarylessManifold.isInteriorPoint
      (fun c hc he => hinj c hc (he.trans hgt.symm)) A'.toContinuousLinearEquiv
      (by simpa only [hgt] using hL) a haD x₀ (hpos t) ?_ (bE.map R) (fun i k hk => ?_) _ ?_
    · refine PiLp.ext fun i => ?_
      rw [haff]
      simp only [x₀, map_perm_apply, Equiv.symm_apply_apply]
      show _ + _ * t.1 i = t.1 i
      ring
    · show (1 / 2 : ℝ) • bE i = A' (a k - a 0)
      rw [hbE i k hk, show a k - a 0 = (1 / 2 : ℝ) • (permVertex π k - permVertex π 0) from by
        simp only [a, LinearMap.id_apply, smul_sub]; abel, map_smul]
    · have hb : (bE.map R).orientation = bE.orientation := by
        rw [Basis.orientation_map, hRo]
      exact hor.imp (fun h => ⟨hb.trans h.1, h.2⟩) fun h => ⟨hb.trans h.1, h.2⟩
  refine ⟨y, _, hFs t, hloc, ?_⟩
  rw [singularChainPush_single]
  have key : HomologousRel {f y.1}ᶜ (Finsupp.single s.toSSet (1 : ℤ))
      (Finsupp.single (singularSimplexMap n (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (affineSimplexOn hg a haD)) 1) := by
    have hmap : singularSimplexMap n (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (affineSimplexOn hg a haD) = SingularSimplex.ofMap
          ⟨fun x => s.toSingular (G (x, 1)), by fun_prop⟩ := by
      refine SingularSimplex.ext_toMap fun x => ?_
      rw [toMap_singularSimplexMap, affineSimplexOn, SingularSimplex.toMap_ofMap,
        SingularSimplex.toMap_ofMap]
      exact (hG x).symm
    rw [hmap]
    refine Manifold.homologousRel_single_ofMap_of_homotopy {f y.1}ᶜ (s.toSingular.comp G)
      (fun x ⟨i, hi⟩ r he => ?_) (fun x => congrArg s.toSingular (Subtype.ext (funext fun j => ?_)))
      fun x => rfl
    · have h1 : G (x, r) = x₀ :=
        s.isEmbedding_toSingular.injective ((Set.mem_singleton_iff.1 he).trans (hFs t))
      have h2 := congrArg (fun z : stdSimplex ℝ (Fin (n + 1)) => z i) h1
      change (r : ℝ) / 2 * x₀ i + (1 - (r : ℝ) / 2) * x i = x₀ i at h2
      rw [hi] at h2
      exact (hpos t i).ne' (by nlinarith [r.2.2, hpos t i] : x₀ i = 0)
    · show x j = ((0 : unitInterval) : ℝ) / 2 * x₀ j + (1 - ((0 : unitInterval) : ℝ) / 2) * x j
      simp
  have := key.symm.single_mul ((Equiv.Perm.sign π : ℤˣ) : ℤ)
  rwa [mul_one] at this

end ShortProofs.TVInvariance
