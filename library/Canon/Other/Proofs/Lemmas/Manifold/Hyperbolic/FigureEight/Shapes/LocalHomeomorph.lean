import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Continuity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EdgeRays
import Canon.Other.Proofs.Lemmas.Topology.LocallyInjective

/-!
# Developing maps of positive shapes are local homeomorphisms

Two points of the six tetrahedra round an edge with one image lie in one tetrahedron, where the
map is injective, as the sectors round the edge share at most sides. Every point has a
neighbourhood in six such tetrahedra, so by invariance of domain the developing map is a local
homeomorphism.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsPositive.isLocalHomeomorph_developing`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

variable {P : Parameters}

/-- The deformed representation on the elements of a cycle. -/
theorem holonomy_cycleElt (hP : P.IsRiley) (c : Fin 2) (n : Fin 6) :
    P.holonomy (cycleElt groupPairing c n) = toIsometryEquiv (cycleElt P.pairing c n) := by
  rw [map_cycleElt, map_cycleElt]
  congr 1
  funext f
  exact holonomy_groupPairing hP f

/-- The twisted weights of a point of a place. -/
def twistedWeights (P : Parameters) (c : Fin 2) (n : Fin 6) (x : UpperHalfSpace3) : Fin 4 → ℝ :=
  weightTwist (P.shift (cycleTile n)) (placeWeights c n x)

/-- The twisted weights are weights, zero exactly where the weights are. -/
theorem twistedWeights_spec {c : Fin 2} {n : Fin 6} {x : UpperHalfSpace3}
    (hx : x ∈ tile (place c n)) :
    IsWeight (P.twistedWeights c n x) ∧
      ∀ k, P.twistedWeights c n x k = 0 ↔ placeWeights c n x k = 0 :=
  ⟨isWeight_weightTwist _ (weightsAt_of_mem hx).1, fun _ =>
    weightTwist_eq_zero_iff (weightsAt_of_mem hx).1.mem_stdSimplex⟩

/-- The image of a point of a place is the point of a combination of the place's vectors. -/
theorem exists_developing_eq (hP : P.IsRiley) {c : Fin 2} {n : Fin 6} {x : UpperHalfSpace3}
    (hx : x ∈ tile (place c n)) :
    0 < (nullSum (P.placeVector c n) (P.twistedWeights c n x) 1 1).re ∧
      0 < (nullSum (P.placeVector c n) (P.twistedWeights c n x)).det.re ∧
        P.developing x = formPoint (nullSum (P.placeVector c n) (P.twistedWeights c n x)) := by
  obtain ⟨hu, -⟩ := weightsAt_of_mem hx
  obtain ⟨h11, hdet⟩ := nullSum_weight_pos hP (cycleTile n) (twistedWeights_spec (P := P) hx).1
  have hform : nullSum (P.placeVector c n) (P.twistedWeights c n x) =
      (cycleElt P.pairing c n).1 * nullSum (P.cusp (cycleTile n)) (P.twistedWeights c n x) *
        (cycleElt P.pairing c n).1ᴴ := nullSum_mulVec _ _ _
  set p := cycleElt P.pairing c n • formPoint (nullSum (P.cusp (cycleTile n))
    (P.twistedWeights c n x))
  have hp : nullSum (P.placeVector c n) (P.twistedWeights c n x) =
      √(nullSum (P.cusp (cycleTile n)) (P.twistedWeights c n x)).det.re • p.toHermitian := by
    rw [hform, toHermitian_smul, toHermitian_formPoint (isHermitian_nullSum _ _) h11 hdet,
      Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ (Real.sqrt_pos.2 hdet).ne']
  obtain ⟨h1, h2⟩ := smul_toHermitian_pos (Real.sqrt_pos.2 hdet) p
  refine ⟨hp ▸ h1, hp ▸ (by rw [h2]; exact pow_pos (Real.sqrt_pos.2 hdet) 2), ?_⟩
  rw [developing_eq hP hx, tileImage, hform, formPoint_congr _ (isHermitian_nullSum _ _) h11 hdet]
  simp only [place, holonomy_cycleElt hP]
  rfl

/-- A combination of the vectors of a place is seen in the plane in its sector. -/
theorem exists_planeImage (hP : P.IsRiley) (c : Fin 2) (n : Fin 6) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : Fin 4 → ℝ,
      nullSum (P.placeVector c n) w 0 1 - P.edgeEnd c * nullSum (P.placeVector c n) w 1 1 =
        (w (backCusp c n) : ℂ) * P.ray c n +
          ((r * w (frontCusp c n) : ℝ) : ℂ) * P.ray c (n + 1) := by
  obtain ⟨r, hr, hrr⟩ := exists_transverse_front hP c n
  obtain ⟨e1, e2⟩ := transverse_edge hP c n
  refine ⟨r, hr, fun w => ?_⟩
  have hsum : nullSum (P.placeVector c n) w 0 1 - P.edgeEnd c * nullSum (P.placeVector c n) w 1 1 =
      ∑ k, (w k : ℂ) * P.transverse c (P.placeVector c n k) := by
    rw [nullSum_apply, nullSum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [transverse]; ring
  rw [hsum, ← Finset.sum_subset (Finset.subset_univ {backCusp c n, frontCusp c n}) fun k _ hk => ?_,
    Finset.sum_pair (cusp_distinct c n).2.2.2.2, hrr, ← ray]
  · push_cast
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases cusp_cases c n k with rfl | rfl | rfl | rfl
    · rw [e1, mul_zero]
    · rw [e2, mul_zero]
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2

/-- Where the sectors are spread out, the null forms of a deformed tetrahedron are independent. -/
theorem linearIndependent_nullForm (hs : P.IsPositive) (c : Fin 2) (n : Fin 6) :
    LinearIndependent ℝ fun k =>
      vecMulVec (P.placeVector c n k) (star (P.placeVector c n k)) := by
  have hP := hs.toIsRiley
  obtain ⟨r, hr, hplane⟩ := exists_planeImage hP c n
  rw [Fintype.linearIndependent_iff]
  intro g hg
  change nullSum (P.placeVector c n) g = 0 at hg
  have hg0 := hplane g
  rw [hg] at hg0
  simp only [Matrix.zero_apply, mul_zero, sub_zero] at hg0
  have hturn := hs.im_conj_ray_mul_pos c n
  have hb0 : g (backCusp c n) = 0 := by
    have h := congrArg (fun z => (conj (P.ray c (n + 1)) * z).im) hg0
    simp at h hturn
    nlinarith
  have hf0 : g (frontCusp c n) = 0 := by
    have h := congrArg (fun z => (conj (P.ray c n) * z).im) hg0
    simp [hb0] at h hturn
    have h' : r * g (frontCusp c n) * ((P.ray c n).re * (P.ray c (n + 1)).im -
        (P.ray c n).im * (P.ray c (n + 1)).re) = 0 := by linarith
    exact ((mul_eq_zero.1 h').resolve_right (by linarith)) |> mul_eq_zero.1 |>.resolve_left hr.ne'
  obtain ⟨⟨s, hse⟩, t, hte⟩ := exists_placeVector_edge hP c n
  have hsupp : ∀ a d, nullSum (P.placeVector c n) g a d =
      (g (cycleEdge c n).1 : ℂ) * (P.placeVector c n (cycleEdge c n).1 a *
        conj (P.placeVector c n (cycleEdge c n).1 d)) +
      (g (cycleEdge c n).2 : ℂ) * (P.placeVector c n (cycleEdge c n).2 a *
        conj (P.placeVector c n (cycleEdge c n).2 d)) := by
    intro a d
    rw [nullSum_apply, ← Finset.sum_subset (Finset.subset_univ
      {(cycleEdge c n).1, (cycleEdge c n).2}) fun k _ hk => ?_, Finset.sum_pair (cycleEdge_ne c n)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases cusp_cases c n k with rfl | rfl | rfl | rfl
    · exact absurd rfl hk.1
    · exact absurd rfl hk.2
    · simp [hb0]
    · simp [hf0]
  have hne : ∀ k, P.placeVector c n k ≠ 0 := fun k hk => by
    obtain ⟨l, hl⟩ : ∃ l, k ≠ l := exists_ne k |>.imp fun _ h => h.symm
    refine hP.cusp_independent (cycleTile n) hl ?_
    have := congrArg (fun v => (cycleElt P.pairing c n)⁻¹.1 *ᵥ v) hk
    simp only [placeVector, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero]
      at this
    simp [this]
  have ht : t ≠ 0 := fun h => hne _ (by rw [hte, h, zero_smul])
  have hs0 : s ≠ 0 := fun h => hne _ (by rw [hse, h, zero_smul])
  have h2 : g (cycleEdge c n).2 = 0 := by
    have h := hsupp 1 1
    rw [hg, hse, hte] at h
    simpa [ht] using h.symm
  have h1 : g (cycleEdge c n).1 = 0 := by
    have h := hsupp 0 0
    rw [hg, hse, hte, h2] at h
    simpa [hs0] using h.symm
  intro k
  rcases cusp_cases c n k with rfl | rfl | rfl | rfl
  exacts [h1, h2, hb0, hf0]

/-- The developing map is injective on one place. -/
theorem eq_of_developing_eq_same (hs : P.IsPositive) {c : Fin 2} {n : Fin 6}
    {x y : UpperHalfSpace3} (hx : x ∈ tile (place c n)) (hy : y ∈ tile (place c n))
    (h : P.developing x = P.developing y) : x = y := by
  have hP := hs.toIsRiley
  obtain ⟨a1, a2, ea⟩ := exists_developing_eq hP hx
  obtain ⟨b1, b2, eb⟩ := exists_developing_eq hP hy
  obtain ⟨wx, -⟩ := twistedWeights_spec (P := P) hx
  obtain ⟨wy, -⟩ := twistedWeights_spec (P := P) hy
  have heq := weights_eq_of_formPoint_eq (linearIndependent_nullForm hs c n) ⟨a1, a2⟩ ⟨b1, b2⟩
    (ea.symm.trans (h.trans eb)) (wx.sum_eq_one.trans wy.sum_eq_one.symm)
    (by rw [wx.sum_eq_one]; exact one_ne_zero)
  obtain ⟨hu, hxu⟩ := weightsAt_of_mem hx
  obtain ⟨hv, hyv⟩ := weightsAt_of_mem hy
  rw [← hxu, ← hyv, weightTwist_injOn (P.shift_neg (cycleTile n)) hu.mem_stdSimplex
    hv.mem_stdSimplex heq]

/-- The developing map is injective on the places round an edge. -/
theorem eq_of_developing_eq (hs : P.IsPositive) {c : Fin 2} {n m : Fin 6}
    {x y : UpperHalfSpace3} (hx : x ∈ tile (place c n)) (hy : y ∈ tile (place c m))
    (h : P.developing x = P.developing y) : x = y := by
  have hP := hs.toIsRiley
  obtain ⟨a1, a2, ea⟩ := exists_developing_eq hP hx
  obtain ⟨b1, b2, eb⟩ := exists_developing_eq hP hy
  obtain ⟨wx, zx⟩ := twistedWeights_spec (P := P) hx
  obtain ⟨wy, zy⟩ := twistedWeights_spec (P := P) hy
  obtain ⟨rx, hrx, planex⟩ := exists_planeImage hP c n
  obtain ⟨ry, hry, planey⟩ := exists_planeImage hP c m
  set M := nullSum (P.placeVector c n) (P.twistedWeights c n x) with hM
  set N := nullSum (P.placeVector c m) (P.twistedWeights c m y) with hN
  obtain ⟨κ, hκ, hMN⟩ : ∃ κ : ℝ, 0 < κ ∧ M = κ • N := by
    refine ⟨√M.det.re / √N.det.re, div_pos (Real.sqrt_pos.2 a2) (Real.sqrt_pos.2 b2), ?_⟩
    have hp := congrArg toHermitian (ea.symm.trans (h.trans eb))
    rw [toHermitian_formPoint (isHermitian_nullSum _ _) a1 a2,
      toHermitian_formPoint (isHermitian_nullSum _ _) b1 b2, ← hM, ← hN] at hp
    have hp' := congrArg (fun K => √M.det.re • K) hp
    simp only [smul_inv_smul₀ (Real.sqrt_pos.2 a2).ne', smul_smul, ← div_eq_mul_inv] at hp'
    exact hp'
  set α := P.twistedWeights c n x (backCusp c n) with hα
  set β := rx * P.twistedWeights c n x (frontCusp c n) with hβ
  set α' := κ * P.twistedWeights c m y (backCusp c m) with hα'
  set β' := κ * (ry * P.twistedWeights c m y (frontCusp c m)) with hβ'
  have hα0 : 0 ≤ α := wx.nonneg _
  have hβ0 : 0 ≤ β := mul_nonneg hrx.le (wx.nonneg _)
  have hα0' : 0 ≤ α' := mul_nonneg hκ.le (wy.nonneg _)
  have hβ0' : 0 ≤ β' := mul_nonneg hκ.le (mul_nonneg hry.le (wy.nonneg _))
  have heq : (α : ℂ) * P.ray c n + (β : ℂ) * P.ray c (n + 1) =
      (α' : ℂ) * P.ray c m + (β' : ℂ) * P.ray c (m + 1) := by
    have e : M 0 1 - P.edgeEnd c * M 1 1 = (κ : ℂ) * (N 0 1 - P.edgeEnd c * N 1 1) := by
      rw [hMN]; simp; ring
    rw [planex, planey] at e
    rw [hα, hβ, hα', hβ']
    push_cast at e ⊢
    linear_combination e
  have backx : α = 0 → placeWeights c n x (backCusp c n) = 0 := (zx _).1
  have backy : α' = 0 → placeWeights c m y (backCusp c m) = 0 := fun h0 =>
    (zy _).1 ((mul_eq_zero.1 h0).resolve_left hκ.ne')
  have frontx : β = 0 → placeWeights c n x (frontCusp c n) = 0 := fun h0 =>
    (zx _).1 ((mul_eq_zero.1 h0).resolve_left hrx.ne')
  by_cases h1 : m = n
  · subst h1
    exact eq_of_developing_eq_same hs hx hy h
  by_cases h2 : m = n + 1
  · subst h2
    have hturn := hs.im_conj_ray_mul_pos c n
    have hturn' := hs.im_conj_ray_mul_pos c (n + 1)
    have e := congrArg (fun z => (conj (P.ray c (n + 1)) * z).im) heq
    simp at e hturn hturn'
    have hα1 : α = 0 := by nlinarith
    exact eq_of_developing_eq_same hs (mem_place_next hx (backx hα1)).1 hy h
  by_cases h3 : n = m + 1
  · subst h3
    have hturn := hs.im_conj_ray_mul_pos c m
    have hturn' := hs.im_conj_ray_mul_pos c (m + 1)
    have e := congrArg (fun z => (conj (P.ray c (m + 1)) * z).im) heq
    simp at e hturn hturn'
    have hα1 : α' = 0 := by nlinarith
    exact eq_of_developing_eq_same hs hx (mem_place_next hy (backy hα1)).1 h
  · obtain ⟨hα1, hβ1⟩ := hs.eq_zero_of_sector_overlap h1 h2 h3 hα0 hβ0 hα0' hβ0' heq
    exact eq_of_developing_eq_same hs (mem_place_of_edge hx (backx hα1) (frontx hβ1) m) hy h

/-- For positive shapes the developing map is a local homeomorphism. -/
theorem IsPositive.isLocalHomeomorph_developing (hP : P.IsPositive) :
    IsLocalHomeomorph P.developing := by
  refine isLocalHomeomorph_of_locallyInjective isOpenEmbedding_toEuclidean
    isOpenEmbedding_toEuclidean (continuous_developing hP.toIsRiley) fun x =>
      ⟨{y | ∀ t, y ∈ tile t → x ∈ tile t}, (isOpen_tileStar x).mem_nhds fun t ht => ht, ?_⟩
  obtain ⟨γ, c, hγ⟩ := exists_cycle_at x
  intro y hy z hz he
  have key : ∀ y ∈ {y | ∀ t, y ∈ tile t → x ∈ tile t}, ∃ n, γ⁻¹ • y ∈ tile (place c n) := by
    intro y hy
    obtain ⟨t, ht⟩ := exists_mem_tile y
    obtain ⟨n, hn, hn'⟩ := hγ t (hy t ht)
    obtain ⟨u, hu, hu'⟩ := ht
    refine ⟨n, u, hu, ?_⟩
    simp only [place, ← hu', hn, hn', mul_smul, inv_smul_smul]
  obtain ⟨n, hn⟩ := key y hy
  obtain ⟨m, hm⟩ := key z hz
  exact MulAction.injective γ⁻¹ (eq_of_developing_eq hP hn hm
    (by rw [developing_smul hP.toIsRiley, developing_smul hP.toIsRiley, he]))

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
