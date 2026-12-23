import Canon.Bordism.FundamentalChain
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.Linearisation
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# A `C¹` triangulation of an oriented manifold carries an orientation

Each top simplex of a triangulation of class `C¹` of a manifold, with or without boundary,
represents, with one sign, the orientation of the manifold at all its inner points, which are
interior points of the manifold.  These signs cancel on every simplex of codimension one with an
inner point in the interior, because a chain whose boundary misses a small neighbourhood represents
the orientation at all of its points or at none; so without boundary they form an orientation of
the triangulation.

## Main results

* `TriangulationB.IsOfClass.isInteriorPoint_toSingular`: top simplices are inside the manifold.
* `TriangulationB.Simplex.isLocalCycleAt_single_of_frame`: the sign of a top simplex is the sign
  of its frame.
* `TriangulationB.IsOfClass.exists_sign_isLocalCycleAt`: the sign of a top simplex.
* `TriangulationB.IsOfClass.exists_signs_cancel`: the signs cancel at interior ridges.
* `TriangulationB.IsOfClass.exists_orientation_isFundamental`: the orientation of the
  triangulation that agrees with the given orientation of the manifold.
-/

open Set Filter Topology Module AbstractSimplicialComplex AlgebraicTopology
open scoped Manifold

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {T : TriangulationB M}

omit [T2Space M] in
/-- A point of a top simplex none of whose barycentric coordinates vanishes is an interior point
of the manifold: the simplex read in a chart has differential onto there. -/
theorem IsOfClass.isInteriorPoint_toSingular (hT : T.IsOfClass I 1) {n : ℕ}
    (hn : finrank ℝ E = n) (s : T.Simplex n) {b : stdSimplex ℝ (Fin (n + 1))} (hb : ∀ i, b i ≠ 0) :
    I.IsInteriorPoint (s.toSingular b) := by
  classical
  let x : T.complex.stdRealization := ⟨stdSimplex.map s.vertex b,
    T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) b⟩
  set X : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ)
  have hx : X ∈ closedFace s.1 := map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) b
  have hpos : ∀ i ∈ s.1, 0 < X i := fun i hi => by
    obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hi)
    show 0 < (stdSimplex.map s.vertex b : Fin T.numVertices → ℝ) (s.vertex j)
    rw [s.map_vertex_apply]
    exact (b.2.1 j).lt_of_ne' (hb j)
  obtain ⟨G, L, δ, -, -, hGeq, -, hGd, hLinj⟩ := hT.exists_chartFun x s.2.1 hx
  obtain ⟨v, hv⟩ : s.1.Nonempty := (T.complex.isRelLowerSet_faces s.2.1).1
  obtain ⟨j, hj1, hjs, -⟩ := exists_edgeParametrisation hv
  have hsurj : Function.Surjective (L.comp j).toLinearMap := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      ((injective_iff_map_eq_zero _).2 fun c hc => funext fun i => by
        simpa [hj1] using congrFun (hLinj (j c) (hjs c).1 (hjs c).2 hc) i)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hv, s.2.2,
      hn, Nat.add_sub_cancel]
  -- directions of the simplex keep a point with positive coordinates inside it
  have hmem : ∀ᶠ c in 𝓝 (0 : s.1.erase v → ℝ), X + j c ∈ closedFace s.1 := by
    have h : ∀ᶠ c in 𝓝 (0 : s.1.erase v → ℝ), ∀ i ∈ s.1, 0 < X i + j c i := by
      refine (Finset.eventually_all s.1).2 fun i hi => ?_
      refine continuousAt_const.eventually_lt ?_ (by simpa using hpos i hi)
      exact (continuous_const.add ((continuous_apply i).comp j.continuous)).continuousAt
    exact h.mono fun c hc =>
      add_mem_closedFace hx (hjs c).1 (hjs c).2 fun i hi => (hc i hi).le
  have hd : HasFDerivAt (fun c => G (X + j c)) (L.comp j) 0 :=
    HasFDerivWithinAt.hasFDerivAt ((show HasFDerivWithinAt G L (closedFace s.1) (X + j 0) by
      rw [map_zero, add_zero]; exact hGd).comp 0
      ((j.hasFDerivAt.const_add X).hasFDerivWithinAt (s := {c | X + j c ∈ closedFace s.1}))
      fun c hc => hc) hmem
  have key := hd.differentiableAt.mem_interior_convex_of_surjective_fderiv hmem I.convex_range
    I.isClosed_range I.nonempty_interior (fun c hc => ?_) (hd.fderiv.symm ▸ hsurj)
  · rw [show X + j 0 = (x : Fin T.numVertices → ℝ) by simp [X], hGeq x hx] at key
    exact key
  · change G (X + j c) ∈ range I
    rw [hGeq ⟨X + j c, mem_biUnion s.2.1 hc⟩ hc]
    exact mem_range_self _

omit [T2Space M] in
omit [FiniteDimensional ℝ E] in
/-- A top simplex represents the orientation at a point none of whose barycentric coordinates
vanishes with the sign of its frame: of the differential, read in the chart at the point, on the
edge vectors from its first vertex. -/
theorem Simplex.isLocalCycleAt_single_of_frame (o : Manifold.Orientation I M) {n : ℕ}
    (hn : finrank ℝ E = n) (s : T.Simplex n) {b : stdSimplex ℝ (Fin (n + 1))} (hb : ∀ i, b i ≠ 0)
    (hint : I.IsInteriorPoint (s.toSingular b)) {G : (Fin T.numVertices → ℝ) → E}
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hGeq : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
      G y = extChartAt I (s.toSingular b) (T.toHomeomorph y))
    (hGd : HasFDerivWithinAt G L (closedFace s.1)
      (stdSimplex.map s.vertex b : Fin T.numVertices → ℝ))
    (bE : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular b)))
    (hbE : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 →
      bE i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1))
    (c : ℤ) (hc : bE.orientation = o.toFun (s.toSingular b) ∧ c = 1 ∨
      bE.orientation = -o.toFun (s.toSingular b) ∧ c = -1) :
    Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet c) (s.toSingular b) := by
  classical
  let D : Set (Fin n → ℝ) := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ 1}
  let q : D → stdSimplex ℝ (Fin (n + 1)) := fun c =>
    ⟨Fin.cons (1 - ∑ i, c.1 i) c.1, fun i => Fin.cases (sub_nonneg.2 c.2.2) c.2.1 i, by
      simp [Fin.sum_univ_succ]⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_subtype_val
  let g : (Fin n → ℝ) → M := fun c => if h : c ∈ D then s.toSingular (q ⟨c, h⟩) else s.toSingular b
  have hgq : ∀ c (h : c ∈ D), g c = s.toSingular (q ⟨c, h⟩) := fun c h => dif_pos h
  have hg : ContinuousOn g D := continuousOn_iff_continuous_domRestrict.2
    ((s.toSingular.continuous.comp hq).congr fun c => (hgq c c.2).symm)
  have htail : ∀ t : stdSimplex ℝ (Fin (n + 1)), (fun i : Fin n => t i.succ) ∈ D := fun t => by
    refine ⟨fun i => t.2.1 _, ?_⟩
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    have h0 : (0 : ℝ) ≤ t.1 0 := t.2.1 0
    show ∑ i : Fin n, t.1 i.succ ≤ 1
    linarith
  have hqtail : ∀ t : stdSimplex ℝ (Fin (n + 1)), q ⟨_, htail t⟩ = t := fun t => by
    refine Subtype.ext (funext (Fin.cases ?_ fun i => rfl))
    have h := t.2.2
    rw [Fin.sum_univ_succ] at h
    show (1 : ℝ) - ∑ i : Fin n, t.1 i.succ = t.1 0
    linarith
  let p : Fin n → ℝ := fun i => b i.succ
  have hgp : g p = s.toSingular b := by rw [hgq p (htail b), hqtail]
  have hD : D ∈ 𝓝 p := by
    have h1 : {c : Fin n → ℝ | (∀ i, 0 < c i) ∧ ∑ i, c i < 1} ∈ 𝓝 p := by
      refine IsOpen.mem_nhds ?_ ⟨fun i => (b.2.1 _).lt_of_ne' (hb _), ?_⟩
      · simp only [Set.ofPred_and, Set.ofPred_forall]
        exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
          (continuous_apply i)).inter (isOpen_lt (continuous_finsetSum _ fun i _ =>
            continuous_apply i) continuous_const)
      · have h := b.2.2
        rw [Fin.sum_univ_succ] at h
        have h0 : 0 < b.1 0 := (b.2.1 0).lt_of_ne' (hb 0)
        show ∑ i : Fin n, b.1 i.succ < 1
        linarith
    exact mem_of_superset h1 fun c hc => ⟨fun i => (hc.1 i).le, hc.2.le⟩
  -- the simplex read in the chart
  let x : T.complex.stdRealization := ⟨stdSimplex.map s.vertex b,
    T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) b⟩
  let W : (Fin (n + 1) → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ s.vertex).toContinuousLinearMap
  have hW : ∀ y : stdSimplex ℝ (Fin (n + 1)),
      W y.1 = (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) :=
    fun y => (stdSimplex.map_coe _ _).symm
  let V : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons (-∑ i, ContinuousLinearMap.proj i)
      fun i => ContinuousLinearMap.proj i)
  let P : (Fin n → ℝ) → (Fin T.numVertices → ℝ) := fun c => W (V c + Pi.single 0 1)
  have hVq : ∀ c (h : c ∈ D), V c + Pi.single 0 1 = (q ⟨c, h⟩).1 := fun c h =>
    funext (Fin.cases (by simp [V, q, ← sub_eq_neg_add]) fun i => by simp [V, q])
  have hPq : ∀ c (h : c ∈ D), P c = (stdSimplex.map s.vertex (q ⟨c, h⟩) : Fin T.numVertices → ℝ) :=
    fun c h => by simp only [P, hVq c h, hW]
  have hPmem : MapsTo P D (closedFace s.1) := fun c h => by
    rw [hPq c h]
    exact map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
  have hPx : P p = (x : Fin T.numVertices → ℝ) := by rw [hPq p (htail b), hqtail]
  have hPd : HasFDerivAt P (W.comp V) p := W.hasFDerivAt.comp p (V.hasFDerivAt.add_const _)
  have hd : HasFDerivAt (fun c => extChartAt I (g p) (g c)) (L.comp (W.comp V)) p := by
    have h1 : HasFDerivWithinAt (G ∘ P) (L.comp (W.comp V)) D p :=
      (show HasFDerivWithinAt G L (closedFace s.1) (P p) by
        rw [hPx]; exact hGd).comp p hPd.hasFDerivWithinAt hPmem
    refine (h1.hasFDerivAt hD).congr_of_eventuallyEq ?_
    filter_upwards [hD] with c hc
    rw [hgp, hgq c hc]
    refine ((congrArg G (hPq c hc)).trans (hGeq ⟨_, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) _⟩ ?_)).symm
    exact map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) _
  -- the differential carries the standard frame to that of the edge vectors
  have hWV : ∀ i : Fin n, W (V (Pi.single i 1)) =
      (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1 : Fin T.numVertices → ℝ) := by
    intro i
    have hV : V (Pi.single i 1) = (Pi.single i.succ 1 - Pi.single 0 1 : Fin (n + 1) → ℝ) := by
      refine funext (Fin.cases ?_ fun j => ?_)
      · simp [V]
      · simp [V, Pi.single_apply]
    rw [hV, map_sub]
    congr 1 <;> exact FunOnFinite.linearMap_piSingle ℝ _ _ _ _
  let L' : (Fin n → ℝ) ≃L[ℝ] E :=
    ((Pi.basisFun ℝ (Fin n)).equiv (show Basis (Fin (finrank ℝ E)) ℝ E from bE)
      (finCongr hn.symm)).toContinuousLinearEquiv
  have hLi : ∀ i : Fin n, L' (Pi.single i 1) = bE (finCongr hn.symm i) := fun i => by
    show (Pi.basisFun ℝ (Fin n)).equiv (show Basis _ ℝ E from bE) (finCongr hn.symm)
      (Pi.single i 1) = _
    rw [← Pi.basisFun_apply, Basis.equiv_apply]
    rfl
  have hL' : (L' : (Fin n → ℝ) →L[ℝ] E) = L.comp (W.comp V) :=
    ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin n)).ext fun i => by
      simp only [Pi.basisFun_apply]
      exact (hLi i).trans ((hbE (finCongr hn.symm i) i.succ (by simp)).trans
        (congrArg L (hWV i).symm)))
  let a : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 fun i => Pi.single i 1
  have haff : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine a t = fun i : Fin n => t i.succ := fun t => by
    rw [SingularSimplex.affine_apply]
    funext i
    simp [a, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply]
  have hbL : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 →
      bE i = L' (a k - a 0) := by
    intro i k hk
    obtain rfl : k = (finCongr hn i).succ := Fin.ext (by simpa using hk)
    simp only [finCongr_apply, a, Fin.cons_succ, Fin.cons_zero, sub_zero]
    exact (hLi (Fin.cast hn i)).symm
  have ha : ∀ t, SingularSimplex.affine a t ∈ D := fun t => (haff t).symm ▸ htail t
  have hS : affineSimplexOn hg a ha = s.toSSet := SingularSimplex.ext_toMap fun t => by
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap, Simplex.toMap_toSSet]
    show g (SingularSimplex.affine a t) = _
    rw [haff, hgq _ (htail t), hqtail]
  rw [← hgp, ← hS]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn hn hg hD (hgp ▸ hint) (fun r hr he => ?_)
    L' (hL' ▸ hd) a ha b (fun k => (b.2.1 k).lt_of_ne' (hb k)) (haff b)
    (show Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (g p)) from bE) hbL c (hgp.symm ▸ hc)
  rw [hgq r hr, hgp] at he
  funext i
  have := congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => y i.succ)
    (s.isEmbedding_toSingular.injective he)
  exact this

omit [T2Space M] in
/-- A top simplex represents the orientation, with a sign, at each point none of whose
barycentric coordinates vanishes. -/
theorem IsOfClass.exists_isLocalCycleAt_single (hT : T.IsOfClass I 1)
    (o : Manifold.Orientation I M) {n : ℕ} (hn : finrank ℝ E = n) (s : T.Simplex n)
    {b : stdSimplex ℝ (Fin (n + 1))} (hb : ∀ i, b i ≠ 0)
    (hint : I.IsInteriorPoint (s.toSingular b)) :
    ∃ c : ℤˣ, Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (c : ℤ)) (s.toSingular b) := by
  classical
  obtain ⟨G, L, -, -, -, hGeq, -, hGd, hLinj⟩ := hT.exists_chartFun
    ⟨stdSimplex.map s.vertex b,
      T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) b⟩
    s.2.1 (map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) b)
  let A : (Fin n → ℝ) →ₗ[ℝ] E := L.toLinearMap.comp (Fintype.linearCombination ℝ fun i =>
    (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1 : Fin T.numVertices → ℝ))
  have hAi : ∀ i, A (Pi.single i 1) =
      L (Pi.single (s.vertex i.succ) 1 - Pi.single (s.vertex 0) 1) := fun i => by simp [A]
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 := hLinj _ (fun i hi => ?_) ?_ hc
    · funext i
      have h1 := congrFun h0 (s.vertex i.succ)
      simpa [Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply,
        s.vertex.injective.eq_iff, Fin.succ_ne_zero, Ne.symm] using h1
    · have hne : ∀ k, i ≠ s.vertex k := fun k e =>
        hi (e ▸ Finset.orderEmbOfFin_mem s.1 s.2.2 k)
      simp [Fintype.linearCombination_apply, Finset.sum_apply, hne]
    · simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum]
  let bE : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (s.toSingular b)) :=
    ((Pi.basisFun ℝ (Fin n)).map (LinearMap.linearEquivOfInjective A hA
      (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin, hn]))).reindex (finCongr hn.symm)
  have hbE : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 →
      bE i = L (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1) := by
    intro i k hk
    obtain rfl : k = (finCongr hn i).succ := Fin.ext (by simpa using hk)
    rw [← hAi]
    show (((Pi.basisFun ℝ (Fin n)).map (LinearMap.linearEquivOfInjective A hA
      (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin, hn]))).reindex
        (finCongr hn.symm)) i = _
    simp [LinearMap.linearEquivOfInjective_apply]
  rcases bE.orientation_eq_or_eq_neg (o.toFun (s.toSingular b)) with h | h
  · exact ⟨1, s.isLocalCycleAt_single_of_frame o hn hb hint hGeq hGd bE hbE 1
      (.inl ⟨h.symm, rfl⟩)⟩
  · exact ⟨-1, s.isLocalCycleAt_single_of_frame o hn hb hint hGeq hGd bE hbE (-1)
      (.inr ⟨by rw [h]; exact (neg_neg bE.orientation).symm, rfl⟩)⟩

/-- **The sign of a top simplex.**  One sign makes a top simplex represent the orientation at all
the points none of whose barycentric coordinates vanishes. -/
theorem IsOfClass.exists_sign_isLocalCycleAt (hT : T.IsOfClass I 1)
    (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) (s : T.Simplex (d + 1)) :
    ∃ c : ℤˣ, ∀ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) →
      Manifold.IsLocalCycleAt o (Finsupp.single s.toSSet (c : ℤ)) (s.toSingular b) := by
  classical
  have hint : ∀ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) →
      I.IsInteriorPoint (s.toSingular b) := fun b hb => hT.isInteriorPoint_toSingular hd s hb
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 2))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  obtain ⟨c, hc⟩ := hT.exists_isLocalCycleAt_single o hd s hb₀ (hint _ hb₀)
  refine ⟨c, fun b hb => ?_⟩
  have hmax : ∀ t ∈ T.complex.faces, s.1 ⊆ t → t = s.1 := fun t ht hst =>
    (Finset.eq_of_subset_of_card_le hst (by
      have hk := Simplex.le_finrank I
        (⟨t, ht, (Nat.sub_add_cancel (Finset.card_pos.2 (T.nonempty_of_mem t ht))).symm⟩ :
          T.Simplex (t.card - 1))
      rw [s.2.2]
      omega)).symm
  let S : Set (stdSimplex ℝ (Fin (d + 2))) := {b | ∀ i, b i ≠ 0}
  have hSo : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hopen : IsOpen (s.toSingular '' S) := isOpen_iff_mem_nhds.2 fun _ ⟨b, hb, he⟩ => by
    obtain ⟨U, hU, hUeq⟩ := s.isEmbedding_toSingular.isInducing.isOpen_iff.1 hSo
    have hbU : b ∈ s.toSingular ⁻¹' U := hUeq ▸ hb
    refine mem_of_superset (inter_mem (he ▸ hU.mem_nhds hbU)
      (he ▸ s.range_toSingular_mem_nhds hmax hb)) ?_
    rintro _ ⟨hy, r, rfl⟩
    exact ⟨r, hUeq ▸ hy, rfl⟩
  have hconn : IsPreconnected S := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have hval : (Subtype.val '' S : Set (Fin (d + 2) → ℝ)) =
        stdSimplex ℝ (Fin (d + 2)) ∩ ⋂ i, {y | 0 < y i} := by
      ext y
      simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨z.2, fun i => (z.2.1 i).lt_of_ne' (hz i)⟩,
        fun ⟨hy, h⟩ => ⟨⟨y, hy⟩, fun i => (h i).ne', rfl⟩⟩
    rw [hval]
    exact ((convex_stdSimplex ℝ _).inter (convex_iInter fun i =>
      convex_halfSpace_gt (LinearMap.proj (R := ℝ) i).isLinear 0)).isPreconnected
  refine Manifold.IsLocalCycleAt.of_isPreconnected hd hopen
    (hconn.image _ s.toSingular.continuous.continuousOn) (fun _ ⟨r, hr, he⟩ => he ▸ hint r hr) ?_
    (mem_image_of_mem _ hb₀) (mem_image_of_mem _ hb) hc
  rw [singularChainBoundary_single_eq_sum_single]
  refine Submodule.sum_mem _ fun i _ => single_mem_singularChainsIn_of_forall_mem _ ?_ _
  rintro y ⟨r, hr, he⟩
  rw [Simplex.toSSet_δ, Simplex.toMap_toSSet, ← Simplex.toSingular_map_succAbove] at he
  exact s.toSingular_stdFace_ne hr i y he.symm

/-- **The signs cancel at interior ridges.**  Some signs make every top simplex represent the
orientation at its inner points, and they cancel on each simplex of codimension one that has an
inner point in the interior of the manifold. -/
theorem IsOfClass.exists_signs_cancel (hT : T.IsOfClass I 1)
    (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ σ : T.Simplex (d + 1) → ℤˣ,
      (∀ s b, (∀ i, b i ≠ 0) → Manifold.IsLocalCycleAt o
        (Finsupp.single s.toSSet ((σ s : ℤˣ) : ℤ)) (s.toSingular b)) ∧
      ∀ (t : T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))), (∀ i, b i ≠ 0) →
        I.IsInteriorPoint (t.toSingular b) → ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
          (if s.face i = t then (-1) ^ (i : ℕ) * ((σ s : ℤˣ) : ℤ) else 0) = 0 := by
  classical
  choose σ hσ using fun s : T.Simplex (d + 1) => hT.exists_sign_isLocalCycleAt o hd s
  refine ⟨σ, hσ, ?_⟩
  set C : singularChain M (d + 1) :=
    ∑ s : T.Simplex (d + 1), Finsupp.single s.toSSet ((σ s : ℤˣ) : ℤ) with hC
  let A : T.Simplex d → ℤ := fun t => ∑ s : T.Simplex (d + 1), ∑ i : Fin (d + 2),
    if s.face i = t then (-1) ^ (i : ℕ) * ((σ s : ℤˣ) : ℤ) else 0
  have hbd : ∀ (s : T.Simplex (d + 1)) (a : ℤ),
      singularChainBoundary M (d + 1) (Finsupp.single s.toSSet a) =
        ∑ i : Fin (d + 2), Finsupp.single (s.face i).toSSet ((-1) ^ (i : ℕ) * a) := fun s a => by
    rw [singularChainBoundary_single_eq_sum_single]
    exact Finset.sum_congr rfl fun i _ => by rw [Simplex.toSSet_δ]
  have hbC : singularChainBoundary M (d + 1) C =
      ∑ t : T.Simplex d, Finsupp.single t.toSSet (A t) := by
    simp only [hC, map_sum, hbd, A, Finsupp.single_finsetSum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (s.face i) (fun t _ ht => by rw [if_neg ht.symm, Finsupp.single_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  -- only the sign of a simplex is seen at its interior points
  have hrel : ∀ (s : T.Simplex (d + 1)) {b : stdSimplex ℝ (Fin (d + 2))}, (∀ i, b i ≠ 0) →
      HomologousRel {s.toSingular b}ᶜ (Finsupp.single s.toSSet ((σ s : ℤˣ) : ℤ)) C := by
    intro s b hb
    have hrest : ∑ t ∈ Finset.univ.erase s, Finsupp.single t.toSSet ((σ t : ℤˣ) : ℤ) ∈
        singularChainsIn M {s.toSingular b}ᶜ (d + 1) := by
      refine Submodule.sum_mem _ fun t ht => single_mem_singularChainsIn_of_forall_mem _
        (fun y hy => ?_) _
      rw [Simplex.toMap_toSSet] at hy
      exact (Finset.mem_erase.1 ht).1 (Simplex.eq_of_toSingular_eq hb hy)
    refine ⟨0, _, hrest, ?_⟩
    rw [map_zero, hC, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    abel
  -- the signs cancel on every simplex of codimension one
  intro t b₀ hb₀ hint
  show A t = 0
  by_contra hne
  obtain ⟨s₁, i₁, hi₁⟩ : ∃ (s : T.Simplex (d + 1)) (i : Fin (d + 2)), s.face i = t := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg (hall s i))
  let x : T.complex.stdRealization := ⟨stdSimplex.map t.vertex b₀,
    T.complex.map_mem_realization t.vertex t.2.1 (Finset.orderEmbOfFin_mem _ _) b₀⟩
  have hxt : (x : Fin T.numVertices → ℝ) ∈ closedFace t.1 :=
    map_mem_closedFace t.vertex (Finset.orderEmbOfFin_mem _ _) b₀
  have ht₁ : s₁.1.erase (s₁.vertex i₁) = t.1 := congrArg Subtype.val hi₁
  obtain ⟨τ, hτ, hτc, hτne, hτsub⟩ := hT.exists_ridge_mate_of_isInteriorPoint s₁.2.1
    (by rw [s₁.2.2, hd]) (Finset.orderEmbOfFin_mem s₁.1 s₁.2.2 i₁) x hint (ht₁.symm ▸ hxt)
    fun t' ht' v hv => by_contra fun hv' => by
      obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin t.1 t.2.2) ▸
        (Finset.mem_coe.2 (ht₁ ▸ hv : v ∈ t.1))
      exact hb₀ j ((t.map_vertex_apply b₀ j).symm.trans (ht'.2 _ hv'))
  let s₂ : T.Simplex (d + 1) := ⟨τ, hτ, by rw [hτc, hd]⟩
  have h12 : s₂ ≠ s₁ := fun h => hτne (congrArg Subtype.val h)
  obtain ⟨i₂, hi₂⟩ := Simplex.exists_face_eq (t := t) (s := s₂) (hi₁ ▸ hτsub)
  let K : Set M := ⋃ t' ∈ (Finset.univ.erase t : Finset (T.Simplex d)), Set.range t'.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t' _ =>
    (isCompact_range t'.toSingular.continuous).isClosed
  have hxK : t.toSingular b₀ ∉ K := by
    intro hx
    obtain ⟨t', ht', y, hy⟩ := Set.mem_iUnion₂.1 hx
    exact (Finset.mem_erase.1 ht').1 (Simplex.eq_of_toSingular_eq hb₀ hy)
  obtain ⟨N, hN, hNK, -, -, hprop⟩ := Manifold.exists_nhds_isLocalCycleAt o hd
    hint (hK.isOpen_compl.mem_nhds hxK)
  obtain ⟨b₁, hb₁, hy₁⟩ := s₁.exists_toSingular_mem_of_face i₁ b₀
    (by rw [hi₁]; exact hN)
  obtain ⟨b₂, hb₂, hy₂⟩ := s₂.exists_toSingular_mem_of_face i₂ b₀
    (by rw [hi₂]; exact hN)
  -- changing the coefficient of one of the simplices removes the face from the boundary
  set e : ℤ := (-1) ^ (i₁ : ℕ) * A t with he
  have hface : ∀ (t' : T.Simplex d) (a : ℤ), t' ≠ t →
      Finsupp.single t'.toSSet a ∈ singularChainsIn M Nᶜ d := fun t' a ht' =>
    single_mem_singularChainsIn_of_forall_mem _ (fun y hy => by
      rw [Simplex.toMap_toSSet] at hy
      exact hNK hy (Set.mem_iUnion₂.2
        ⟨t', Finset.mem_erase.2 ⟨ht', Finset.mem_univ _⟩, y, rfl⟩)) _
  have hbN : singularChainBoundary M (d + 1) (C - Finsupp.single s₁.toSSet e) ∈
      singularChainsIn M Nᶜ d := by
    have hsq : (-1 : ℤ) ^ (i₁ : ℕ) * e = A t := by
      rw [he, ← mul_assoc, ← mul_pow]
      norm_num
    rw [map_sub, hbC, hbd, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase Finset.univ
        (fun i => Finsupp.single (s₁.face i).toSSet ((-1) ^ (i : ℕ) * e)) (Finset.mem_univ i₁),
      hi₁, hsq, add_sub_add_left_eq_sub]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun t' ht' => hface t' _ (Finset.mem_erase.1 ht').1)
      (Submodule.sum_mem _ fun i hi => hface _ _ fun h =>
        (Finset.mem_erase.1 hi).1 (s₁.face_injective (h.trans hi₁.symm)))
  have hmiss : Finsupp.single s₁.toSSet e ∈
      singularChainsIn M {s₂.toSingular b₂}ᶜ (d + 1) :=
    single_mem_singularChainsIn_of_forall_mem _ (fun y hy => by
      rw [Simplex.toMap_toSSet] at hy
      exact h12 (Simplex.eq_of_toSingular_eq hb₂ hy).symm) _
  have hloc₂ : Manifold.IsLocalCycleAt o (C - Finsupp.single s₁.toSSet e)
      (s₂.toSingular b₂) := by
    refine ((hσ s₂ b₂ hb₂).of_homologousRel (hrel s₂ hb₂)).of_homologousRel
      ⟨0, _, Submodule.neg_mem _ hmiss, ?_⟩
    rw [map_zero]
    abel
  have hloc₁ := hprop _ hbN _ hy₂ _ hy₁ hloc₂
  obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hd (hT.isInteriorPoint_toSingular hd s₁ hb₁)
    ((hσ s₁ b₁ hb₁).of_homologousRel (hrel s₁ hb₁)) hloc₁
  refine (hσ s₁ b₁ hb₁).zsmul_not_homologousRel_zero hd
    (hT.isInteriorPoint_toSingular hd s₁ hb₁)
    (N := e * ((σ s₁ : ℤˣ) : ℤ))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hne) (Units.ne_zero _))
    ⟨w, u, hu, ?_⟩
  rw [hw, Finsupp.smul_single, smul_eq_mul, mul_assoc, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, mul_one]
  abel

/-- **A `C¹` triangulation of an oriented manifold has an orientation that agrees with the given
one.**  The signs are those with which the top simplices represent the orientation. -/
theorem IsOfClass.exists_orientation_isFundamental [BoundarylessManifold I M]
    (hT : T.IsOfClass I 1) (o : Manifold.Orientation I M) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    ∃ oT : T.Orientation (d + 1), oT.IsFundamental o := by
  classical
  obtain ⟨σ, hσ, hA⟩ := hT.exists_signs_cancel o hd
  refine ⟨⟨σ, fun t ht => ?_⟩, hd, fun s b hb => hσ s b fun i => (hb i).ne'⟩
  rw [finsum_eq_sum_of_fintype]
  by_cases htc : t.card = d + 1
  · exact (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
      if_congr (by rw [Subtype.ext_iff]; rfl) rfl rfl).symm.trans
        (hA ⟨t, ht, htc⟩ stdSimplex.barycenter
          (fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          BoundarylessManifold.isInteriorPoint)
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun h => htc ?_
    rw [← h, Finset.card_erase_of_mem
      (show s.vertex i ∈ s.1 from Finset.orderEmbOfFin_mem _ _ i), s.2.2]
    rfl

end TriangulationB
