/-
Simplicial chains from singular chains of a simply connected space over a triangulated space.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Fine
import Canon.Lemmas.Triangulation.UniversalChains.VertexSubdivision
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# Labels in a simply connected space over a triangulated space

A map of a simply connected space to a triangulated space that sends a chosen point to the base
point labels every point by a lifted vertex, using the class of any path from the chosen point.
Labelling a fine subdivision of a singular chain gives a chain of lifted simplices.  This commutes
with the boundaries and takes the singular simplex of a lifted simplex back to it.  Therefore a
singular chain bounding the singular chain of a chain of lifted simplices yields a simplicial
chain bounding that, all of whose vertices are labels of points of the singular chain.

* `TriangulationB.coverLabel`: the label of a point.
* `TriangulationB.subdivLabel`: labelled subdivisions of singular chains.
* `TriangulationB.liftSingular`: the singular chain of a chain of lifted simplices.
* `TriangulationB.exists_mulVec_eq_of_sbdry_eq`: simplicial fillings from singular fillings.
-/

open Set Finsupp TupleComplex SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {E : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] (f : C(E, X)) (e₀ : E) {x₀ : X} (hf : f e₀ = x₀)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The lifted vertex near a point of a simply connected space over a triangulated space. -/
noncomputable def coverLabel (e : E) : Fin T.numVertices × FundamentalGroup X x₀ :=
  T.pathLabel γ ((Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath e₀ e).map f.continuous)).cast hf.symm rfl)

/-- Every path from the chosen point gives the label. -/
theorem coverLabel_eq {e : E} (q : Path e₀ e) :
    T.coverLabel f e₀ hf γ e =
      T.pathLabel γ ((Path.Homotopic.Quotient.mk (q.map f.continuous)).cast hf.symm rfl) := by
  rw [coverLabel,
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ q).map f)]

/-- The labels of a fine tuple in a singular simplex are compatible. -/
theorem isCompatible_coverLabel {n k : ℕ} (σ : C(Splx n, E)) {w : Fin (k + 1) → Splx n}
    (hw : T.IsFine (f.comp σ) w) : T.IsCompatible γ (T.coverLabel f e₀ hf γ ∘ σ ∘ w) := by
  have hmem : ∀ i, (w i : Fin (n + 1) → ℝ) ∈
      convexHull ℝ (range fun i => (w i : Fin (n + 1) → ℝ)) := fun i =>
    subset_convexHull ℝ _ ⟨i, rfl⟩
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm (f (σ (w 0)))).2
    exact ⟨s, hs, fun i => AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxs
      (hw (w i) (w 0) (hmem i) (hmem 0)).ne'⟩
  · set seg := segmentPath (convex_stdSimplex ℝ (Fin (n + 1))) (w i) (w j) with hseg
    simp only [Function.comp_apply]
    rw [T.coverLabel_eq f e₀ hf γ
      ((PathConnectedSpace.somePath e₀ (σ (w i))).trans (seg.map σ.continuous))]
    have htrans : (Path.Homotopic.Quotient.mk (((PathConnectedSpace.somePath e₀ (σ (w i))).trans
        (seg.map σ.continuous)).map f.continuous)).cast hf.symm rfl =
        ((Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath e₀ (σ (w i))).map
          f.continuous)).cast hf.symm rfl).trans
            (Path.Homotopic.Quotient.mk (seg.map (f.comp σ).continuous)) := by
      subst hf
      simp [Path.map_trans]
    rw [htrans]
    exact T.pathLabel_trans γ _ _ fun t => hw _ _ (hmem i)
      ((convex_convexHull ℝ _).lineMap_mem (hmem i) (hmem j) t.2)

/-- On a convex set the label is that of the segment. -/
theorem coverLabel_eq_pointLabel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    [SimplyConnectedSpace C] (f : C(C, X)) (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀) (c : C) :
    T.coverLabel f c₀ hf γ c = T.pointLabel f hC c₀ hf γ c :=
  T.coverLabel_eq f c₀ hf γ (segmentPath hC c₀ c)

/-- The vertices of a fine subdivision of a singular simplex, labelled and oriented. -/
noncomputable def subdivLabel (j n : ℕ) :
    SChain E n →ₗ[ℤ] (T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :=
  Finsupp.linearCombination ℤ fun σ =>
    T.orientTuples γ n (TupleComplex.map (T.coverLabel f e₀ hf γ ∘ σ) (n + 1) (vertexSubdiv j n))

/-- The labelled subdivision of a singular simplex. -/
theorem subdivLabel_single (j n : ℕ) (σ : C(Splx n, E)) :
    T.subdivLabel f e₀ hf γ j n (single σ 1) =
      T.orientTuples γ n
        (TupleComplex.map (T.coverLabel f e₀ hf γ ∘ σ) (n + 1) (vertexSubdiv j n)) := by
  rw [subdivLabel, linearCombination_single, one_smul]

omit [SimplyConnectedSpace E] in
/-- The subdivisions of the simplices of a chain are fine from some stage on. -/
theorem exists_forall_isFine_vertexSubdiv {n : ℕ} (c : SChain E n) :
    ∃ j₀, ∀ j ≥ j₀, ∀ σ ∈ c.support, ∀ w ∈ (vertexSubdiv j n).support,
      T.IsFine (f.comp σ) w := by
  choose m₀ hm₀ using fun σ : C(Splx n, E) =>
    T.exists_forall_isFine_map (f.comp σ) (ContinuousMap.id (Splx n))
  refine ⟨c.support.sup m₀, fun j hj σ hσ w hw => hm₀ σ j ((Finset.le_sup hσ).trans hj) w ?_⟩
  rw [TupleComplex.map, Finsupp.lmapDomain_apply]
  erw [Finsupp.mapDomain_id]
  exact hw

/-- Labelled subdivisions commute with the boundary on fine chains. -/
theorem subdivLabel_sbdry (j n : ℕ) (c : SChain E (n + 1))
    (hc : ∀ σ ∈ c.support, ∀ w ∈ (vertexSubdiv j (n + 1)).support, T.IsFine (f.comp σ) w) :
    T.subdivLabel f e₀ hf γ j n (sbdry E n c) =
      (T.universalBoundary γ n).mulVec (T.subdivLabel f e₀ hf γ j (n + 1) c) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← smul_single_one σ, map_smul, map_smul, map_smul, Matrix.mulVec_smul]
  congr 1
  rw [subdivLabel_single, ← T.orientTuples_bdry γ _ fun w hw => ?_]
  · rw [← TupleComplex.map_bdry, bdry_vertexSubdiv, sbdry_single, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, subdivLabel_single]
    congr 2
    rw [TupleComplex.map, TupleComplex.map, TupleComplex.map, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    rfl
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact T.isCompatible_coverLabel f e₀ hf γ σ (hc σ hσ v hv)

/-- A lifted simplex with a non-zero coefficient in a labelled subdivision has as vertices labels
of points of one of the singular simplices. -/
theorem exists_of_coeff_subdivLabel_ne_zero {j n : ℕ} {c : SChain E n} {s : T.Simplex n}
    {g : FundamentalGroup X x₀} (h : (T.subdivLabel f e₀ hf γ j n c s).coeff g ≠ 0) :
    ∃ σ ∈ c.support, ∀ i, ∃ t, T.coverLabel f e₀ hf γ (σ t) = T.liftTuple γ s g i := by
  classical
  have h' : (∑ σ ∈ c.support, c σ • T.orientTuples γ n
      (TupleComplex.map (T.coverLabel f e₀ hf γ ∘ σ) (n + 1) (vertexSubdiv j n)) s).coeff g ≠ 0 := by
    simpa [subdivLabel, linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h'
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨w, hw, hwi⟩ := T.exists_of_coeff_orientTuples_ne_zero γ (c := TupleComplex.map
    (T.coverLabel f e₀ hf γ ∘ σ) (n + 1) (vertexSubdiv j n)) (s := s) (g := g)
    fun h0 => hne (by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero])
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  exact ⟨σ, hσ, fun i => (hwi i).elim fun l hl => ⟨v l, hl⟩⟩

section Lifts

variable (L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, E))

/-- The singular chain of a chain of lifted simplices. -/
noncomputable def liftSingular (n : ℕ) :
    (T.Simplex n → MonoidAlgebra ℤ (FundamentalGroup X x₀)) →ₗ[ℤ] SChain E n :=
  ∑ s, (Finsupp.linearCombination ℤ fun g => single (L n s g) 1) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap ∘ₗ LinearMap.proj s

omit [SimplyConnectedSpace E] in
/-- The singular chain of a lifted simplex. -/
theorem liftSingular_single (n : ℕ) [DecidableEq (T.Simplex n)] (s : T.Simplex n)
    (g : FundamentalGroup X x₀) (a : ℤ) :
    T.liftSingular L n (Pi.single s (MonoidAlgebra.single g a)) = a • single (L n s g) 1 := by
  simp only [liftSingular, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single s (fun q _ hq => by rw [Pi.single_eq_of_ne hq]; simp)
    (fun h => absurd (Finset.mem_univ s) h), Pi.single_eq_same]
  exact linearCombination_single ℤ a g

variable {L}

omit [SimplyConnectedSpace E] in
/-- The singular chains of lifted simplices commute with the boundaries. -/
theorem liftSingular_universalBoundary
    (hface : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
    (n : ℕ) (x : T.Simplex (n + 1) → MonoidAlgebra ℤ (FundamentalGroup X x₀)) :
    T.liftSingular L n ((T.universalBoundary γ n).mulVec x) =
      sbdry E n (T.liftSingular L (n + 1) x) := by
  classical
  rw [T.eq_sum_smul_single x]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g _ => ?_
  rw [universalBoundary_mulVec_single, liftSingular_single, one_smul, sbdry_single, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, liftSingular_single, one_smul, hface]

variable (hrange : ∀ n s g t, f (L n s g t) = Simplex.toSingular s t)
  (hface : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
  (hzero : ∀ (s : T.Simplex 0) g,
    T.coverLabel f e₀ hf γ (L 0 s g (stdSimplex.vertex 0)) = (s.vertex 0, g))

omit [SimplyConnectedSpace E] in
include hrange in
/-- The nearest vertices to the singular simplex of a lifted simplex are its vertices. -/
theorem nearVertex_lift_mem {n : ℕ} (s : T.Simplex n) (g : FundamentalGroup X x₀) (t : Splx n) :
    T.nearVertex (f (L n s g t)) ∈ s.1 := by
  have h := T.coords_nearVertex_pos (f (L n s g t))
  rw [hrange] at h ⊢
  refine AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero ?_ h.ne'
  change ((T.toHomeomorph.symm (T.toHomeomorph _) : T.complex.stdRealization) :
    Fin T.numVertices → ℝ) ∈ _
  rw [T.toHomeomorph.symm_apply_apply]
  exact AbstractSimplicialComplex.map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) t

include hrange hface hzero in
/-- **Labelling inverts fine subdivided lifts.** -/
theorem exists_forall_subdivLabel_single :
    ∀ (n : ℕ) [DecidableEq (T.Simplex n)] (s : T.Simplex n) (g : FundamentalGroup X x₀),
      ∃ j₀, ∀ j ≥ j₀, T.subdivLabel f e₀ hf γ j n (single (L n s g) 1) =
        Pi.single s (MonoidAlgebra.single g (1 : ℤ))
  | 0, _, s, g => ⟨0, fun j _ => by
      rw [subdivLabel_single, vertexSubdiv_zero_right, map_single,
        show (T.coverLabel f e₀ hf γ ∘ L 0 s g) ∘ (fun i => stdSimplex.vertex i) =
            T.liftTuple γ s g from funext fun i => by
          rw [show i = 0 from Fin.fin_one_eq_zero i]
          simpa [liftTuple, T.edgeLoop_self γ] using hzero s g,
        orientTuples_liftTuple]⟩
  | n + 1, _, s, g => by
      classical
      choose j₀ hj₀ using fun k : Fin (n + 2) =>
        exists_forall_subdivLabel_single n (s.face k)
          (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g)
      obtain ⟨m₀, hm₀⟩ := T.exists_forall_isFine_vertexSubdiv f (single (L (n + 1) s g) (1 : ℤ))
      refine ⟨max m₀ (Finset.univ.sup j₀), fun j hj => ?_⟩
      have hbdry := T.subdivLabel_sbdry f e₀ hf γ j n _ (hm₀ j ((le_max_left _ _).trans hj))
      rw [sbdry_single, map_sum] at hbdry
      simp only [map_smul, hface] at hbdry
      rw [Finset.sum_congr rfl fun k _ => congrArg _ (hj₀ k j
        (((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)).trans hj)),
        ← universalBoundary_mulVec_single] at hbdry
      have hsupp : ∀ w ∈ (TupleComplex.map (T.coverLabel f e₀ hf γ ∘ L (n + 1) s g) (n + 2)
          (vertexSubdiv j (n + 1))).support, ∀ l, (w l).1 ∈ s.1 := fun w hw l => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
        exact T.nearVertex_lift_mem f hrange s g (v l)
      rw [subdivLabel_single, T.orientTuples_eq_single γ s _ hsupp] at hbdry ⊢
      exact congrArg _ (T.eq_of_mulVec_single_eq γ s hbdry.symm)

include hrange hface hzero in
/-- **Simplicial fillings from singular fillings.** A singular chain of the space whose boundary is
the singular chain of a chain of lifted simplices gives a chain of lifted simplices with that
boundary, all of whose vertices are labels of points of the singular chain. -/
theorem exists_mulVec_eq_of_sbdry_eq {k : ℕ}
    (z : T.Simplex k → MonoidAlgebra ℤ (FundamentalGroup X x₀)) (w : SChain E (k + 1))
    (hw : sbdry E k w = T.liftSingular L k z) :
    ∃ y, (T.universalBoundary γ k).mulVec y = z ∧ ∀ s g, (y s).coeff g ≠ 0 →
      ∃ σ ∈ w.support, ∀ i, ∃ t, T.coverLabel f e₀ hf γ (σ t) = T.liftTuple γ s g i := by
  classical
  choose j₀ hj₀ using fun (s : T.Simplex k) (g : FundamentalGroup X x₀) =>
    T.exists_forall_subdivLabel_single f e₀ hf γ hrange hface hzero k s g
  obtain ⟨m₀, hm₀⟩ := T.exists_forall_isFine_vertexSubdiv f w
  let j := max m₀ (Finset.univ.sup fun s => (z s).coeff.support.sup (j₀ s))
  refine ⟨T.subdivLabel f e₀ hf γ j (k + 1) w, ?_,
    fun s g h => T.exists_of_coeff_subdivLabel_ne_zero f e₀ hf γ h⟩
  rw [← T.subdivLabel_sbdry f e₀ hf γ j k w (hm₀ j (le_max_left _ _)), hw]
  conv_rhs => rw [T.eq_sum_smul_single z]
  conv_lhs => rw [T.eq_sum_smul_single z]
  simp only [map_sum, map_smul, liftSingular_single, one_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g hg => ?_
  rw [hj₀ s g j (((Finset.le_sup (f := j₀ s) hg).trans
    (Finset.le_sup (f := fun s => (z s).coeff.support.sup (j₀ s)) (Finset.mem_univ s))).trans
      (le_max_right _ _))]

end Lifts

end TriangulationB
