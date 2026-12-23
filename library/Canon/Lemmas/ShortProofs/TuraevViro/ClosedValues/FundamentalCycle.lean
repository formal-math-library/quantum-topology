/-
Fundamental cycles from positive orderings of the top simplices.
-/
import Canon.Lemmas.Manifold.LocalCycleAffine
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.EdgeFrame
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.SimplexLocalHomology
import Canon.Triangulation.PositiveOrdering

/-!
# Fundamental cycles from positive orderings

An ordering of the vertices of a top simplex which is positive for an orientation of the manifold
makes the simplex, taken with the sign of the ordering, represent that orientation at its inner
points.  On a connected manifold without boundary a cycle which represents the orientation at
one point is a fundamental cycle, so an oriented triangulation with one positive ordering of the
given sign has a fundamental cycle as its chain.

## Main results

* `ShortProofs.TVClosedValues.isLocalCycleAt_single_of_isPositiveOrdering`: the local class of a
  positively ordered simplex.
* `ShortProofs.TVClosedValues.isFundamentalCycle_of_isPositiveOrdering`: the chain of an oriented
  triangulation with a positive ordering is a fundamental cycle.
-/

open Set Filter Topology Module AlgebraicTopology AbstractSimplicialComplex TriangulationB
open scoped Manifold

noncomputable section

namespace ShortProofs.TVClosedValues

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices of the standard simplex of `ℝⁿ`, numbered by a permutation `π`: the vertex
`π j.succ` is the unit vector `j` and the vertex `π 0` is the origin. -/
abbrev permVertex {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if π i.succ = k then 1 else 0

/-- The frame of the vertices numbered by `π` has determinant the sign of `π`. -/
theorem det_permVertex_sub {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun j => permVertex π j.succ - permVertex π 0) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  classical
  let L : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj i.succ)
  have hLa : ∀ k, L (Pi.single (π.symm k) 1) = permVertex π k := fun k => PiLp.ext fun i => by
    simp [L, Pi.single_apply, Equiv.eq_symm_apply]
  have hid : edgeFrameDet L id = 1 := by
    have : (Matrix.of fun i j : Fin n =>
        L (Pi.single (id j.succ) 1 - Pi.single (id 0) 1) i) = 1 := by
      ext i j
      simp [L, Matrix.one_apply, Pi.single_apply, Fin.succ_ne_zero]
    rw [edgeFrameDet, this, Matrix.det_one]
  have hw : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun j => permVertex π j.succ - permVertex π 0) = edgeFrameDet L (id ∘ π.symm) := by
    rw [Basis.det_apply, edgeFrameDet]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply, map_sub, hLa]
  rw [hw, edgeFrameDet_comp_perm, hid, mul_one, Equiv.Perm.sign_symm]

/-- An isomorphism carrying the standard orientation to `oE` carries the frame of the vertices
numbered by `π` to a frame of orientation `sign π • oE`. -/
theorem exists_frame_orientation {n : ℕ} (hn : finrank ℝ E = n) (π : Equiv.Perm (Fin (n + 1)))
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E) (oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (hA : _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
        (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)) = oE) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 →
        b i = A (permVertex π k - permVertex π 0)) ∧
      (b.orientation = oE ∧ ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 1 ∨
        b.orientation = -oE ∧ ((Equiv.Perm.sign π : ℤˣ) : ℤ) = -1) := by
  classical
  let e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdet := det_permVertex_sub π
  have hwb := e.is_basis_iff_det.2 (hdet.symm ▸ isUnit_iff_ne_zero.2
    (by exact_mod_cast (Equiv.Perm.sign π).ne_zero : ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)) ≠ 0))
  let b₀ : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := Basis.mk hwb.1 hwb.2.ge
  let b : Basis (Fin (finrank ℝ E)) ℝ E := (b₀.map A).reindex (finCongr hn.symm)
  refine ⟨b, fun i k hk => ?_, ?_⟩
  · obtain rfl : k = (finCongr hn i).succ := Fin.ext (by simpa using hk)
    simp [b, b₀]
  have hoE : ((e.map A).reindex (finCongr hn.symm)).orientation = oE := by
    rw [← hA, ← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp [e]
  have hdetE : ((e.map A).reindex (finCongr hn.symm)).det b =
      ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
    rw [← hdet]
    simp only [b, Basis.det_reindex, Basis.det_map, b₀, Basis.coe_mk, Function.comp_def,
      Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · refine Or.inl ⟨?_, by rw [h1]; rfl⟩
    rw [← hoE, eq_comm, Basis.orientation_eq_iff_det_pos, hdetE, h1]
    norm_num
  · refine Or.inr ⟨?_, by rw [h1]; rfl⟩
    refine (b.orientation_eq_or_eq_neg oE).elim (fun h2 => absurd h2 ?_) fun h2 => by
      rw [h2]
      exact (neg_neg b.orientation).symm
    rw [← hoE, Basis.orientation_eq_iff_det_pos, hdetE, h1]
    norm_num

/-- The image of a point of the standard simplex under a permutation of the vertices. -/
theorem map_perm_apply {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : stdSimplex.map π x j = x (π.symm j) := by
  classical
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    ← Equiv.eq_symm_apply]

/-- The barycentric coordinates of a point of the open simplex are positive. -/
theorem barycentric_pos {n : ℕ} (t : openSimplex n) :
    ∀ j, 0 < (barycentric t : stdSimplex ℝ (Fin (n + 1))) j :=
  Fin.cases (sub_pos.2 t.2.2) t.2.1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {T : TriangulationB M}

/-- A top simplex, with the sign of a positive ordering of its vertices, represents the
orientation at every inner point. -/
theorem isLocalCycleAt_single_of_isPositiveOrdering {o : Manifold.Orientation I M}
    {n : ℕ} [NeZero n] (hn : finrank ℝ E = n) (s : T.Simplex n) (π : Equiv.Perm (Fin (n + 1)))
    (h : T.IsPositiveOrdering o (s.vertex ∘ π)) (t : openSimplex n) :
    Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet ((Equiv.Perm.sign π : ℤˣ) : ℤ))
      (s.toSingular (stdSimplex.map π (barycentric t))) := by
  classical
  obtain ⟨-, hs, F, hF, hpres⟩ := h
  -- the closed simplex in `ℝⁿ` and the coordinates of the ordering on it
  let D : Set (EuclideanSpace ℝ (Fin n)) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ 1}
  let q : D → stdSimplex ℝ (Fin (n + 1)) := fun c =>
    ⟨Fin.cons (1 - ∑ i, c.1 i) (fun i => c.1 i),
      fun i => Fin.cases (sub_nonneg.2 c.2.2) c.2.1 i, by simp [Fin.sum_univ_succ]⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _
    · simp only [Fin.cons_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
    · simp only [Fin.cons_succ]
      exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  let S : C(stdSimplex ℝ (Fin (n + 1)), M) :=
    ⟨fun x => s.toSingular (stdSimplex.map π x),
      s.toSingular.continuous.comp (stdSimplex.continuous_map _)⟩
  let g : EuclideanSpace ℝ (Fin n) → M := fun c => if h : c ∈ D then S (q ⟨c, h⟩) else
    S (barycentric t)
  have hgq : ∀ c (h : c ∈ D), g c = S (q ⟨c, h⟩) := fun c h => dif_pos h
  have hg : ContinuousOn g D := continuousOn_iff_continuous_domRestrict.2
    ((S.continuous.comp hq).congr fun c => (hgq c c.2).symm)
  have hUD : ∀ u : openSimplex n, (u : EuclideanSpace ℝ (Fin n)) ∈ D := fun u =>
    ⟨fun i => (u.2.1 i).le, u.2.2.le⟩
  have hqu : ∀ u : openSimplex n, q ⟨u.1, hUD u⟩ = barycentric u := fun u => rfl
  have hgF : ∀ u : openSimplex n, g u.1 = F u := by
    intro u
    rw [hgq _ (hUD u), hqu]
    refine Eq.trans ?_ (hF u).symm
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    exact congrArg (fun x : stdSimplex ℝ (Fin T.numVertices) => (x : Fin T.numVertices → ℝ))
      (stdSimplex.map_comp_apply _ _ _)
  have hpD : D ∈ 𝓝 (t : EuclideanSpace ℝ (Fin n)) :=
    mem_of_superset ((openSimplex n).isOpen.mem_nhds t.2) fun c hc => hUD ⟨c, hc⟩
  -- the derivative of the parametrisation in the preferred chart
  obtain ⟨A, hA, hAo⟩ := hpres t
  have hdF : MDifferentiableAt (𝓡 n) I F t := by
    by_contra hnd
    have hzero := mfderiv_zero_of_not_mdifferentiableAt hnd
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    exact hv (A.injective ((hA v).trans ((DFunLike.congr_fun hzero v).trans (map_zero A).symm)))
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
      hx ▸ hdF.hasMFDerivAt.2.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
    rw [hL']
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(openSimplex n).isOpen.mem_nhds t.2,
      Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓡 n) (openSimplex n) t] with c hc hsym
    have hsymm : ((extChartAt (𝓡 n) t).symm c : EuclideanSpace ℝ (Fin n)) = c := by
      rw [hsym]
      rfl
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [← hgF, ← hgF, hsymm]
  have hint : I.IsInteriorPoint (g t.1) := BoundarylessManifold.isInteriorPoint
  have hinj : ∀ c ∈ D, g c = g t.1 → c = t.1 := by
    intro c hc he
    rw [hgq c hc, hgq _ (hUD t)] at he
    have h1 := s.isEmbedding_toSingular.injective he
    have h2 : q ⟨c, hc⟩ = q ⟨t.1, hUD t⟩ := Subtype.ext (funext fun i => by
      have := congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => stdSimplex.map π.symm y i) h1
      simp only [map_perm_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at this
      exact this)
    refine PiLp.ext fun i => ?_
    exact congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => y i.succ) h2
  -- the affine simplex of the increasing order
  have haff : ∀ (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin n),
      SingularSimplex.affine (permVertex π) x i = x (π i.succ) := fun x i => by
    simp [SingularSimplex.affine_apply, Finset.sum_apply]
  have hmap : ∀ (x : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)),
      stdSimplex.map π.symm x j = x (π j) := fun x j => by
    rw [map_perm_apply, Equiv.symm_symm]
  have haD : ∀ x, SingularSimplex.affine (permVertex π) x ∈ D := fun x => by
    have hsum := (stdSimplex.map π.symm x).2.2
    rw [Fin.sum_univ_succ] at hsum
    have h0 : (0 : ℝ) ≤ (stdSimplex.map π.symm x).1 0 := (stdSimplex.map π.symm x).2.1 0
    refine ⟨fun i => (haff x i).symm ▸ x.2.1 _, ?_⟩
    have h1 : ∑ i, SingularSimplex.affine (permVertex π) x i =
        ∑ i : Fin n, (stdSimplex.map π.symm x).1 i.succ :=
      Finset.sum_congr rfl fun i _ => (haff x i).trans (hmap x i.succ).symm
    rw [h1]
    have hsum' : (stdSimplex.map π.symm x).1 0 +
        ∑ i : Fin n, (stdSimplex.map π.symm x).1 i.succ = 1 := hsum
    linarith
  have hqa : ∀ x, q ⟨_, haD x⟩ = stdSimplex.map π.symm x := fun x => by
    have hsum := (stdSimplex.map π.symm x).2.2
    rw [Fin.sum_univ_succ] at hsum
    refine Subtype.ext (funext (Fin.cases ?_ fun i => ?_))
    · show (1 : ℝ) - ∑ i, SingularSimplex.affine (permVertex π) x i = _
      rw [Finset.sum_congr rfl fun i _ => (haff x i).trans (hmap x i.succ).symm]
      have hsum' : (stdSimplex.map π.symm x).1 0 +
          ∑ i : Fin n, (stdSimplex.map π.symm x).1 i.succ = 1 := hsum
      show (1 : ℝ) - ∑ i : Fin n, (stdSimplex.map π.symm x).1 i.succ =
        (stdSimplex.map π.symm x).1 0
      linarith
    · exact (haff x i).trans (hmap x i.succ).symm
  have hS : affineSimplexOn hg (permVertex π) haD = s.toSSet := SingularSimplex.ext_toMap fun x => by
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap, Simplex.toMap_toSSet]
    show g (SingularSimplex.affine (permVertex π) x) = _
    rw [hgq _ (haD x), hqa]
    refine congrArg s.toSingular ?_
    rw [stdSimplex.map_comp_apply, Equiv.self_comp_symm, stdSimplex.map_id_apply]
  -- the frame and its sign
  obtain ⟨bE, hbE, hor⟩ := exists_frame_orientation hn π A' (o.toFun (F t)) hAo
  have key : ∀ {y : M} (_ : g t.1 = y), o.toFun y = o.toFun (F t) → Manifold.IsLocalCycleAt o
      (Finsupp.single s.toSSet ((Equiv.Perm.sign π : ℤˣ) : ℤ)) y := by
    rintro y rfl hy
    rw [← hS]
    refine Manifold.isLocalCycleAt_single_affineSimplexOn hn hg hpD hint hinj
      A'.toContinuousLinearEquiv hL (permVertex π) haD (stdSimplex.map π (barycentric t))
      (fun k => map_perm_apply π _ k ▸ barycentric_pos t _) ?_ bE hbE _ ?_
    · refine PiLp.ext fun i => (haff _ i).trans ?_
      rw [map_perm_apply, Equiv.symm_apply_apply]
      rfl
    · exact hy ▸ hor
  have hgt : g t.1 = S (barycentric t) := (hgq _ (hUD t)).trans (congrArg S (hqu t))
  have hy : S (barycentric t) = F t := hgt.symm.trans (hgF t)
  refine key hgt ?_
  show o.toFun (S (barycentric t)) = _
  rw [hy]

/-- **A cycle with one positive simplex is fundamental.**  On a connected manifold without
boundary the chain of an oriented triangulation is a fundamental cycle as soon as one positive
ordering of a top simplex has the sign of the simplex. -/
theorem isFundamentalCycle_of_isPositiveOrdering [FiniteDimensional ℝ E] [T2Space M]
    [PreconnectedSpace M]
    {o : Manifold.Orientation I M} {n : ℕ} [NeZero n] (hn : finrank ℝ E = n)
    (oT : T.Orientation n) (s : T.Simplex n) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : Equiv.Perm.sign π = oT.sign s) (h : T.IsPositiveOrdering o (s.vertex ∘ π)) :
    Manifold.IsFundamentalCycle o oT.singularChain := by
  classical
  have hz := oT.singularChainBoundary_singularChain
  obtain ⟨t⟩ : Nonempty (openSimplex n) :=
    ⟨⟨WithLp.toLp 2 fun _ => 1 / (n + 1 : ℝ), fun i => by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith⟩⟩
  have hb : ∀ i, (stdSimplex.map π (barycentric t) : stdSimplex ℝ (Fin (n + 1))) i ≠ 0 := by
    intro i
    rw [map_perm_apply]
    exact (barycentric_pos t _).ne'
  have hloc : Manifold.IsLocalCycleAt o oT.singularChain
      (s.toSingular (stdSimplex.map π (barycentric t))) := by
    refine (isLocalCycleAt_single_of_isPositiveOrdering hn s π h t).of_homologousRel ?_
    refine ⟨0, ∑ t' ∈ Finset.univ.erase s, Finsupp.single t'.toSSet ((oT.sign t' : ℤˣ) : ℤ),
      ?_, ?_⟩
    rotate_left
    · rw [map_zero, hπ, Orientation.singularChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      abel
    · refine Submodule.sum_mem _ fun t' ht' => single_mem_singularChainsIn_of_forall_mem _
        (fun y hy => ?_) _
      rw [Simplex.toMap_toSSet] at hy
      exact (Finset.mem_erase.1 ht').1 (Simplex.eq_of_toSingular_eq hb hy)
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, by rw [hz]; exact Submodule.zero_mem _,
    fun x _ => ?_⟩
  exact Manifold.IsLocalCycleAt.of_isPreconnected hn isOpen_univ isPreconnected_univ
    (fun y _ => BoundarylessManifold.isInteriorPoint) (by rw [hz]; exact Submodule.zero_mem _)
    (mem_univ _) (mem_univ x) hloc

end ShortProofs.TVClosedValues

end
