/-
A triangulation of the boundary of a curve extends over the curve.
-/
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.Triangulation.Realization

/-!
# Extending a triangulation of the boundary of a curve

A compact topological one-manifold is cut into finitely many arcs by finitely many points, the
boundary points among them.  The points and a middle point of every arc are the vertices of a
triangulation, in which the boundary points are not joined to each other.

## Main results

* `AbstractSimplicialComplex.exists_homeomorph_of_edges`: a space that is cut into arcs by finitely
  many points is the realisation of a graph.
* `FloerAnalysis.OneManifold.exists_arcs`, `FloerAnalysis.OneManifold.exists_arcs_through`: a
  compact one-manifold is cut into arcs, also at given points.
* `TriangulationB.exists_curve_triangulation`: given points are vertices of a triangulation.
* `TriangulationB.exists_curve_extension`: a triangulation of the boundary extends.
-/

open Set Function Topology AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace AbstractSimplicialComplex

/-- A point of the realisation with a coordinate one is a vertex. -/
theorem eq_vertex_of_apply_eq_one {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)
    {y : K.stdRealization} {v : V} (h : (y : V → ℝ) v = 1) : y = K.vertex v := by
  classical
  have hy := K.realization_subset_stdSimplex y.2
  refine Subtype.ext (funext fun w => ?_)
  rw [vertex_apply]
  split_ifs with hw
  · rw [hw, h]
  · have h2 := Finset.add_le_sum (s := Finset.univ) (fun i _ => hy.1 i) (Finset.mem_univ v)
      (Finset.mem_univ w) (Ne.symm hw)
    rw [hy.2, h] at h2
    exact le_antisymm (by linarith) (hy.1 w)

/-- **Spaces cut into arcs.**  If finitely many arcs with different end points cover a space and
meet in end points alone, and no two have the same end points, then the space is the realisation of
the graph whose edges are the arcs. -/
theorem exists_homeomorph_of_edges {X V J : Type*} [TopologicalSpace X] [T2Space X] [Fintype V]
    [Finite J] {p : V → X} (hp : Injective p) {γ : J → ℝ → X}
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1)) {a b : J → V} (ha : ∀ i, γ i 0 = p (a i))
    (hb : ∀ i, γ i 1 = p (b i)) (hab : ∀ i, a i ≠ b i)
    (hedge : ∀ i i', s(a i, b i) = s(a i', b i') → i = i')
    (hout : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∉ range p)
    (hinj : ∀ i i', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, γ i t = γ i' t' → i = i' ∧ t = t')
    (hcov : ∀ x, ∃ i, x ∈ γ i '' Icc 0 1) :
    ∃ (K : AbstractSimplicialComplex V) (e : K.stdRealization ≃ₜ X),
      (∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ i, ∀ v ∈ s, v = a i ∨ v = b i) ∧
        ∀ v, e (K.vertex v) = p v := by
  classical
  have hends {v : V} {i : J} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : γ i t = p v) :
      t = 0 ∧ v = a i ∨ t = 1 ∧ v = b i := by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨rfl, hp (h.symm.trans (ha i))⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr ⟨rfl, hp (h.symm.trans (hb i))⟩
    exact absurd ⟨v, h.symm⟩ (hout i t ⟨h0, h1⟩)
  let K : AbstractSimplicialComplex V :=
    { faces := {s | s.Nonempty ∧ ∃ i, ∀ v ∈ s, v = a i ∨ v = b i}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht =>
        ⟨ht, hs.2.imp fun i hi v hv => hi v (hts hv)⟩⟩
      singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by
        obtain ⟨i, t, ht, h⟩ := hcov (p v)
        refine ⟨i, fun w hw => ?_⟩
        rw [Finset.mem_singleton.1 hw]
        exact (hends ht h).imp And.right And.right⟩ }
  -- the edges, in the realisation and in the space
  let r (q : J × Icc (0 : ℝ) 1) : V → ℝ :=
    (1 - (q.2 : ℝ)) • Pi.single (a q.1) 1 + (q.2 : ℝ) • Pi.single (b q.1) 1
  have hr (q : J × Icc (0 : ℝ) 1) : r q ∈ closedFace {a q.1, b q.1} :=
    convex_closedFace _ (single_mem_closedFace (by simp)) (single_mem_closedFace (by simp))
      (sub_nonneg.2 q.2.2.2) q.2.2.1 (sub_add_cancel _ _)
  have hrK (q : J × Icc (0 : ℝ) 1) : r q ∈ K.stdRealization :=
    closedFace_subset_realization K (s := {a q.1, b q.1})
      ⟨by simp, q.1, fun v hv => by simpa using hv⟩ (hr q)
  let ρ (q : J × Icc (0 : ℝ) 1) : K.stdRealization := ⟨r q, hrK q⟩
  let π (q : J × Icc (0 : ℝ) 1) : X := γ q.1 q.2
  have hra (q : J × Icc (0 : ℝ) 1) : r q (a q.1) = 1 - q.2 := by
    simp [r, hab]
  have hrb (q : J × Icc (0 : ℝ) 1) : r q (b q.1) = q.2 := by
    simp [r, (hab _).symm]
  have hπ0 {q : J × Icc (0 : ℝ) 1} (h : (q.2 : ℝ) = 0) : π q = p (a q.1) :=
    (congrArg (γ q.1) h).trans (ha q.1)
  have hπ1 {q : J × Icc (0 : ℝ) 1} (h : (q.2 : ℝ) = 1) : π q = p (b q.1) :=
    (congrArg (γ q.1) h).trans (hb q.1)
  have hv (q : J × Icc (0 : ℝ) 1) (v : V) : π q = p v ↔ r q = Pi.single v 1 := by
    constructor
    · intro h
      rcases hends q.2.2 h with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
      · simp [r, h0]
      · simp [r, h1]
    · intro h
      have h1 := hra q
      have h2 := hrb q
      rw [h, Pi.single_apply] at h1 h2
      by_cases hva : a q.1 = v
      · rw [if_pos hva] at h1
        rw [hπ0 (by linarith), hva]
      · have hvb : b q.1 = v := by_contra fun hne => by
          rw [if_neg hva] at h1
          rw [if_neg hne] at h2
          linarith
        rw [if_pos hvb] at h2
        rw [hπ1 h2.symm, hvb]
  have hmid (q : J × Icc (0 : ℝ) 1) (h : ∀ v, π q ≠ p v) : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne q.2.2.1 fun h0 => h _ (hπ0 h0.symm),
      lt_of_le_of_ne q.2.2.2 fun h1 => h _ (hπ1 h1)⟩
  have hker (q q' : J × Icc (0 : ℝ) 1) : ρ q = ρ q' ↔ π q = π q' := by
    rw [Subtype.ext_iff]
    change r q = r q' ↔ _
    by_cases h : ∃ v, π q = p v
    · obtain ⟨v, h⟩ := h
      rw [(hv q v).1 h, h, eq_comm, ← hv, eq_comm]
    by_cases h' : ∃ v, π q' = p v
    · obtain ⟨v, h'⟩ := h'
      rw [(hv q' v).1 h', h', ← hv]
    have ht := hmid q (not_exists.1 h)
    have ht' := hmid q' (not_exists.1 h')
    constructor
    · intro he
      have hsub {q q' : J × Icc (0 : ℝ) 1} (he : r q = r q') (ht : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
          (a q.1 = a q'.1 ∨ a q.1 = b q'.1) ∧ (b q.1 = a q'.1 ∨ b q.1 = b q'.1) := by
        have h1 : r q (a q.1) ≠ 0 := by rw [hra]; linarith [ht.2]
        have h2 : r q (b q.1) ≠ 0 := by rw [hrb]; exact ht.1.ne'
        rw [he] at h1 h2
        exact ⟨by simpa using mem_of_mem_closedFace_of_ne_zero (hr q') h1,
          by simpa using mem_of_mem_closedFace_of_ne_zero (hr q') h2⟩
      have hi : q.1 = q'.1 := hedge _ _ (by
        rw [Sym2.eq_iff]
        rcases hsub he ht with ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.trans h2.symm) (hab _)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) (hab _))
      have h2 : (q.2 : ℝ) = q'.2 := by rw [← hrb, he, hi, hrb]
      exact congrArg π (Prod.ext hi (Subtype.ext h2))
    · intro he
      obtain ⟨hi, h2⟩ := hinj _ _ _ ht _ ht' he
      rw [show q = q' from Prod.ext hi (Subtype.ext h2)]
  let : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  have hπ : Continuous π := continuous_prod_of_discrete_left.2 fun i =>
    (hγ i).comp_continuous continuous_subtype_val fun t => t.2
  have hρ : Continuous ρ := Continuous.subtype_mk
    (continuous_prod_of_discrete_left.2 fun i => by dsimp only [r]; fun_prop) _
  have hρs : Surjective ρ := by
    rintro ⟨y, hy⟩
    obtain ⟨s, ⟨-, i, hs⟩, hys⟩ := mem_iUnion₂.1 hy
    have h0 (v : V) (h : v ≠ a i ∧ v ≠ b i) : y v = 0 :=
      hys.2 v fun hv => (hs v hv).elim h.1 h.2
    have hsum : y (a i) + y (b i) = 1 :=
      (Fintype.sum_eq_add _ _ (hab i) h0).symm.trans hys.1.2
    refine ⟨(i, ⟨y (b i), hys.1.1 _, by linarith [hys.1.1 (a i)]⟩),
      Subtype.ext (funext fun v => ?_)⟩
    by_cases hva : v = a i
    · rw [hva]
      exact (hra _).trans (by linarith)
    by_cases hvb : v = b i
    · rw [hvb]
      exact hrb _
    exact ((hr _).2 v (by simp [hva, hvb])).trans (h0 v ⟨hva, hvb⟩).symm
  have hπs : Surjective π := fun x => by
    obtain ⟨i, t, ht, h⟩ := hcov x
    exact ⟨(i, ⟨t, ht⟩), h⟩
  have hq : IsQuotientMap ρ := hρ.isClosedMap.isQuotientMap hρ hρs
  let F (z : K.stdRealization) : X := π (surjInv hρs z)
  have hF (q : J × Icc (0 : ℝ) 1) : F (ρ q) = π q := (hker _ _).1 (surjInv_eq hρs (ρ q))
  have hFc : Continuous F := hq.continuous_iff.2 (by rwa [show F ∘ ρ = π from funext hF])
  have hFb : Bijective F := by
    refine ⟨fun z z' h => ?_, fun x => ?_⟩
    · obtain ⟨q, rfl⟩ := hρs z
      obtain ⟨q', rfl⟩ := hρs z'
      exact (hker q q').2 (by rwa [hF, hF] at h)
    · obtain ⟨q, rfl⟩ := hπs x
      exact ⟨ρ q, hF q⟩
  refine ⟨K, hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb), fun s => Iff.rfl,
    fun v => ?_⟩
  obtain ⟨q, hq'⟩ := hπs (p v)
  rw [← hq', ← hF]
  exact congrArg F (Subtype.ext ((K.coe_vertex v).trans ((hv q v).1 hq').symm))

end AbstractSimplicialComplex

namespace FloerAnalysis.OneManifold

/-- **Cutting a one-manifold into arcs through given points.**  A compact one-manifold is cut by
finitely many points, the boundary points and given ones among them, into finitely many arcs with
different end points, each of which lies in the domain of a chart. -/
theorem exists_arcs_through {N : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 1) N] {F : Set N} (hF : F.Finite) :
    ∃ (P : Set N) (J : Set (Set N)) (γ : J → ℝ → N), P.Finite ∧ J.Finite ∧
      (𝓡∂ 1).boundary N ⊆ P ∧ F ⊆ P ∧ (∀ i, ContinuousOn (γ i) (Icc 0 1)) ∧
      (∀ i, ∃ x, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ (chartAt (EuclideanHalfSpace 1) x).source) ∧
      (∀ i, γ i 0 ∈ P ∧ γ i 1 ∈ P ∧ γ i 0 ≠ γ i 1) ∧ (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∉ P) ∧
      (∀ i i', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, γ i t = γ i' t' → i = i' ∧ t = t') ∧
      ∀ x, ∃ i, x ∈ γ i '' Icc 0 1 := by
  obtain ⟨P, hP, hb, hcut⟩ : ∃ P : Set N, P.Finite ∧ (∀ z ∈ (𝓡∂ 1).boundary N ∪ F, z ∈ P) ∧
      ∀ y ∉ P, ∃ x a b, Icc a b ⊆ coordRange x ∧ param x a ∈ P ∧ param x b ∈ P ∧
        y ∈ param x '' Ioo a b := by
    obtain ⟨P, hP, hb, hcut⟩ := exists_cut_points N
    exact ⟨P ∪ F, hP.union hF, fun z => Or.imp_left fun hz => hb z (isBoundaryPoint_iff_coord.1 hz),
      fun y hy => have ⟨x, a, b, h, ha, hb, hy⟩ := hcut y (mt Or.inl hy)
        ⟨x, a, b, h, Or.inl ha, Or.inl hb, hy⟩⟩
  let J : Set (Set N) := {C | ∃ y ∉ P, connectedComponentIn Pᶜ y = C}
  have harc (C : J) : ∃ x c e, c < e ∧ Icc c e ⊆ coordRange x ∧ closure C.1 = param x '' Icc c e ∧
      closure C.1 ∩ P = {param x c, param x e} := by
    obtain ⟨C, y, hy, rfl⟩ := C
    exact exists_arc hP hcut hy
  choose x c e hce hsub hcl hend using harc
  have hfin (p : N) (hp : p ∈ P) : (arcsAt P p).ncard ≠ 0 := by
    by_cases h : coord p p = 0
    · simp [(ncard_arcsAt hP hcut hp).1 h]
    · simp [(ncard_arcsAt hP hcut hp).2 h]
  have hJ : J.Finite := (hP.biUnion fun p hp => finite_of_ncard_ne_zero (hfin p hp)).subset
    fun C hC => by
      have h : param (x ⟨C, hC⟩) (c ⟨C, hC⟩) ∈ closure C ∩ P := (hend ⟨C, hC⟩).ge (Or.inl rfl)
      exact mem_iUnion₂.2 ⟨_, h.2, h.1, hC⟩
  -- the arcs, parametrised by the unit interval
  let γ (C : J) (t : ℝ) : N := param (x C) (c C + t * (e C - c C))
  have hℓ (C : J) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c C + t * (e C - c C) ∈ Icc (c C) (e C) :=
    ⟨by nlinarith [ht.1, hce C], by nlinarith [ht.2, hce C]⟩
  have hγi (C : J) : InjOn (γ C) (Icc 0 1) := fun t ht t' ht' h =>
    mul_right_cancel₀ (sub_ne_zero.2 (hce C).ne') (add_left_cancel
      (injOn_param (x C) (hsub C (hℓ C t ht)) (hsub C (hℓ C t' ht')) h))
  have hγc (C : J) : ContinuousOn (γ C) (Icc 0 1) :=
    ((continuousOn_param (x C)).mono (hsub C)).comp (by fun_prop) (hℓ C)
  have hcl' (C : J) : closure C.1 = γ C '' Icc 0 1 := by
    rw [hcl]
    refine subset_antisymm ?_ (image_subset_iff.2 fun t ht => mem_image_of_mem _ (hℓ C t ht))
    rintro _ ⟨s, hs, rfl⟩
    have h := sub_pos.2 (hce C)
    refine ⟨(s - c C) / (e C - c C), ⟨div_nonneg (sub_nonneg.2 hs.1) h.le,
      (div_le_one h).2 (by linarith [hs.2])⟩, congrArg (param (x C)) ?_⟩
    rw [div_mul_cancel₀ _ h.ne', add_sub_cancel]
  have hend' (C : J) : closure C.1 ∩ P = {γ C 0, γ C 1} := by
    rw [hend]
    simp [γ]
  have hP' (C : J) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : γ C t ∉ P := fun h => by
    have hmem := Ioo_subset_Icc_self ht
    rcases (hend' C).le ⟨(hcl' C).ge (mem_image_of_mem _ hmem), h⟩ with h | h
    · exact ht.1.ne' (hγi C hmem (left_mem_Icc.2 zero_le_one) h)
    · exact ht.2.ne (hγi C hmem (right_mem_Icc.2 zero_le_one) h)
  have hC (C : J) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : connectedComponentIn Pᶜ (γ C t) = C := by
    obtain ⟨y, hy, hyC⟩ := C.2
    obtain ⟨s, hs, rfl⟩ := (hcl' C).le (subset_closure (hyC ▸ mem_connectedComponentIn hy))
    have hs' : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs.1 fun h => hy (h ▸ ((hend' C).ge (Or.inl rfl)).2),
        lt_of_le_of_ne hs.2 fun h => hy (h ▸ ((hend' C).ge (Or.inr rfl)).2)⟩
    rw [← hyC]
    exact (connectedComponentIn_eq ((isPreconnected_Ioo.image _ ((hγc C).mono
      Ioo_subset_Icc_self)).subset_connectedComponentIn (mem_image_of_mem _ hs')
        (show γ C '' Ioo 0 1 ⊆ Pᶜ from image_subset_iff.2 (hP' C)) (mem_image_of_mem _ ht))).symm
  refine ⟨P, J, γ, hP, hJ, fun z hz => hb z (Or.inl hz), fun z hz => hb z (Or.inr hz), hγc,
    fun C => ⟨x C, fun t ht => param_mem_source (hsub C (hℓ C t ht))⟩,
    fun C => ⟨((hend' C).ge (Or.inl rfl)).2, ((hend' C).ge (Or.inr rfl)).2, fun h =>
      zero_ne_one (hγi C (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)⟩, hP',
    fun C C' t ht t' ht' h => ?_, fun z => ?_⟩
  · obtain rfl : C = C' := Subtype.ext ((hC C t ht).symm.trans (by rw [h]; exact hC C' t' ht'))
    exact ⟨rfl, hγi C (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') h⟩
  · by_cases hz : z ∈ P
    · obtain ⟨C, hzC, hCJ⟩ := nonempty_of_ncard_ne_zero (hfin z hz)
      exact ⟨⟨C, hCJ⟩, (hcl' ⟨C, hCJ⟩).le hzC⟩
    · exact ⟨⟨_, z, hz, rfl⟩, (hcl' _).le (subset_closure (mem_connectedComponentIn hz))⟩

/-- **Cutting a one-manifold into arcs.**  A compact one-manifold is cut by finitely many points,
the boundary points among them, into finitely many arcs with different end points, each of which
lies in the domain of a chart. -/
theorem exists_arcs (N : Type*) [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 1) N] :
    ∃ (P : Set N) (J : Set (Set N)) (γ : J → ℝ → N), P.Finite ∧ J.Finite ∧
      (𝓡∂ 1).boundary N ⊆ P ∧ (∀ i, ContinuousOn (γ i) (Icc 0 1)) ∧
      (∀ i, ∃ x, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ (chartAt (EuclideanHalfSpace 1) x).source) ∧
      (∀ i, γ i 0 ∈ P ∧ γ i 1 ∈ P ∧ γ i 0 ≠ γ i 1) ∧ (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∉ P) ∧
      (∀ i i', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, γ i t = γ i' t' → i = i' ∧ t = t') ∧
      ∀ x, ∃ i, x ∈ γ i '' Icc 0 1 := by
  obtain ⟨P, J, γ, hP, hJ, hb, -, h⟩ := exists_arcs_through (N := N) finite_empty
  exact ⟨P, J, γ, hP, hJ, hb, h⟩

end FloerAnalysis.OneManifold

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A triangulation of a discrete space has only vertices. -/
theorem exists_eq_singleton [DiscreteTopology Y] (T : TriangulationB Y)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) : ∃ v, s = {v} := by
  obtain ⟨v, hv⟩ := T.nonempty_of_mem s hs
  refine ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩
  have : PreconnectedSpace (closedFace s) := Subtype.preconnectedSpace
    (convex_closedFace s).isPreconnected
  let f (z : closedFace s) : Y :=
    T.toHomeomorph ⟨z, closedFace_subset_realization T.complex hs z.2⟩
  have hf : Continuous f := T.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)
  have h := PreconnectedSpace.constant ‹_› hf (x := ⟨_, single_mem_closedFace hw⟩)
    (y := ⟨_, single_mem_closedFace hv⟩)
  have h' := congrFun (congrArg Subtype.val (T.toHomeomorph.injective h)) w
  by_contra hne
  simp [hne] at h'

/-- **Given points as vertices.**  Finitely many points of a compact topological one-manifold are
vertices of a triangulation, with their order kept and no two of them joined by an edge. -/
theorem exists_curve_triangulation [CompactSpace X] (hX : TopManifold.IsTopologicalManifold 1 X)
    {k : ℕ} {f : Fin k → X} (hf : Injective f) :
    ∃ (T : TriangulationB X) (e : Fin k ↪ Fin T.numVertices), (∀ a b, a < b → e a < e b) ∧
      (∀ t : Finset (Fin k), t.map e ∈ T.faces ↔ ∃ v, t = {v}) ∧
        ∀ v, T.toHomeomorph (T.complex.vertex (e v)) = f v := by
  obtain ⟨-, ht2, ⟨hc⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hX
  obtain ⟨P, J, γ, hP, hJ, -, hb, hγ, -, hends, hout, hinj, hcov⟩ :=
    FloerAnalysis.OneManifold.exists_arcs_through (finite_range f)
  -- the given points, the other cut points and the middle points of the arcs
  have := hJ.to_subtype
  obtain ⟨m, g, hg, hgr⟩ := ((hP.sdiff (t := range f)).union
    (finite_range fun C : J => γ C (1 / 2))).fin_param
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hfP (v) : f v ∈ P := hb ⟨v, rfl⟩
  let q : Fin (k + m) → X := Fin.append f g
  have hq : Injective q := Fin.append_injective_iff.2 ⟨hf, hg, fun v w h => by
    rcases hgr.le ⟨w, rfl⟩ with h' | ⟨C, h'⟩
    · exact h'.2 ⟨v, h⟩
    · exact hout C _ hhalf (by rw [show γ C (1 / 2) = f v from h'.trans h.symm]; exact hfP v)⟩
  have hqf (v) : q (Fin.castAddEmb m v) = f v := Fin.append_left f g v
  have hqP (z : X) (hz : z ∈ P) : ∃ k, q k = z := by
    by_cases hzf : z ∈ range f
    · obtain ⟨v, rfl⟩ := hzf
      exact ⟨_, hqf v⟩
    · obtain ⟨w, rfl⟩ := hgr.ge (Or.inl ⟨hz, hzf⟩)
      exact ⟨Fin.natAdd _ w, Fin.append_right f g w⟩
  have hqm (C : J) : ∃ k, q k = γ C (1 / 2) := by
    obtain ⟨w, hw⟩ := hgr.ge (Or.inr ⟨C, rfl⟩)
    exact ⟨Fin.natAdd _ w, (Fin.append_right f g w).trans hw⟩
  have hqr (k) : q k ∈ P ∨ ∃ C, q k = γ C (1 / 2) := by
    refine Fin.addCases (fun v => Or.inl ?_) (fun w => ?_) k
    · exact (hqf v).symm ▸ hfP v
    · rw [show q (Fin.natAdd _ w) = g w from Fin.append_right f g w]
      exact (hgr.le ⟨w, rfl⟩).imp And.left fun ⟨C, h⟩ => ⟨C, h.symm⟩
  -- the halves of the arcs
  let s (b : Bool) (t : ℝ) : ℝ := if b then 1 - t / 2 else t / 2
  have hs0 (b : Bool) : s b 0 = 0 ∨ s b 0 = 1 := by cases b <;> simp [s]
  have hs1 (b : Bool) : s b 1 = 1 / 2 := by cases b <;> norm_num [s]
  have hsI (b : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : s b t ∈ Icc (0 : ℝ) 1 := by
    cases b <;> simp only [s, mem_Icc, if_true, if_false, Bool.false_eq_true] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hsO (b : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : s b t ∈ Ioo (0 : ℝ) 1 := by
    cases b <;> simp only [s, mem_Ioo, if_true, if_false, Bool.false_eq_true] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hsi {b b' : Bool} {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
      (h : s b t = s b' t') : b = b' ∧ t = t' := by
    cases b <;> cases b' <;>
      simp only [s, if_true, if_false, Bool.false_eq_true, reduceCtorEq, false_and,
        true_and] at h ⊢ <;>
      linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hsc (b : Bool) : Continuous (s b) := by
    cases b <;> simp only [s, if_true, if_false, Bool.false_eq_true] <;> fun_prop
  have hP0 (h : J × Bool) : γ h.1 (s h.2 0) ∈ P := by
    rcases hs0 h.2 with h0 | h0 <;> rw [h0]
    exacts [(hends h.1).1, (hends h.1).2.1]
  choose a ha using fun h : J × Bool => hqP _ (hP0 h)
  choose b hb' using hqm
  have hnot (h : J × Bool) (C : J) : a h ≠ b C := fun he =>
    hout C _ hhalf (hb' C ▸ he ▸ ha h ▸ hP0 h)
  -- a half is given by its ends
  have hedge (h h' : J × Bool) (hh : s(a h, b h.1) = s(a h', b h'.1)) : h = h' := by
    rcases Sym2.eq_iff.1 hh with ⟨h1, h2⟩ | ⟨h1, -⟩
    · obtain ⟨C, i⟩ := h
      obtain ⟨C', i'⟩ := h'
      obtain rfl : C = C' := (hinj _ _ _ hhalf _ hhalf (by rw [← hb', ← hb', h2])).1
      have h3 : γ C (s i 0) = γ C (s i' 0) := by rw [← ha (C, i), h1, ha]
      have h4 := (hends C).2.2
      cases i <;> cases i' <;> simp [s, h4, h4.symm] at h3 ⊢
    · exact absurd h1 (hnot h h'.1)
  have hout' (h : J × Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : γ h.1 (s h.2 t) ∉ range q := by
    rintro ⟨k, hk⟩
    rcases hqr k with h1 | ⟨C, h1⟩
    · exact hout h.1 _ (hsO h.2 t ht) (hk ▸ h1)
    · have h2 := (hinj _ _ _ (hsO h.2 t ht) _ hhalf (hk.symm.trans h1)).2
      exact ht.2.ne (hsi (b' := h.2) (t' := 1) ⟨ht.1.le, ht.2⟩ (right_mem_Icc.2 zero_le_one)
        (h2.trans (hs1 _).symm)).2
  have hcov' (x : X) : ∃ h : J × Bool, x ∈ (fun t => γ h.1 (s h.2 t)) '' Icc 0 1 := by
    obtain ⟨C, t, ht, rfl⟩ := hcov x
    rcases le_total t (1 / 2) with h | h
    · exact ⟨(C, false), 2 * t, ⟨by linarith [ht.1], by linarith⟩, congrArg (γ C) (by simp [s])⟩
    · exact ⟨(C, true), 2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩,
        congrArg (γ C) (by simp only [s, if_true]; ring)⟩
  obtain ⟨K, e, hK, he⟩ := exists_homeomorph_of_edges hq
    (γ := fun (h : J × Bool) t => γ h.1 (s h.2 t)) (a := a) (b := fun h => b h.1)
    (fun h => (hγ h.1).comp (hsc h.2).continuousOn (hsI h.2))
    (fun h => (ha h).symm) (fun h => (hb' h.1).symm ▸ congrArg _ (hs1 h.2)) (fun h => hnot h h.1)
    hedge hout' (fun h h' t ht t' ht' hh =>
      have h1 := hinj _ _ _ (hsO h.2 t ht) _ (hsO h'.2 t' ht') hh
      have h2 := hsi ⟨ht.1.le, ht.2⟩ (Ioo_subset_Icc_self ht') h1.2
      ⟨Prod.ext h1.1 h2.1, h2.2⟩) hcov'
  refine ⟨ofHomeomorph K e, Fin.castAddEmb m, fun a b h => h, fun t => ?_, fun v =>
    (he _).trans (hqf v)⟩
  refine (hK _).trans ⟨fun ⟨hne, h, ht⟩ => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Finset.map_nonempty.1 hne
    have key (w) (hw : w ∈ t) : Fin.castAddEmb m w = a h :=
      (ht _ (Finset.mem_map_of_mem _ hw)).resolve_right fun he => hout h.1 _ hhalf (by
        rw [← hb', ← he, hqf]
        exact hfP w)
    exact ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw =>
      (Fin.castAddEmb m).injective ((key w hw).trans (key v hv).symm)⟩⟩
  · rintro ⟨v, rfl⟩
    rw [Finset.map_singleton]
    exact (hK _).1 (K.singleton_mem _)

/-- **Extension of a triangulation from the boundary of a curve.**  A triangulation of the boundary
of a compact topological one-manifold, a finite set of points, extends to one of the manifold, with
the order of the vertices kept and no two of them joined by an edge. -/
theorem exists_curve_extension [CompactSpace X] (hX : TopManifold.IsTopologicalManifold 1 X)
    (TY : TriangulationB Y) {j : Y → X} (hj : IsEmbedding j)
    (hjb : range j = TopManifold.boundary 1 X) :
    ∃ (T : TriangulationB X) (e : Fin TY.numVertices ↪ Fin T.numVertices),
      (∀ a b, a < b → e a < e b) ∧ (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
        ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
            T.toHomeomorph y' = j (TY.toHomeomorph y) := by
  obtain ⟨-, ht2, ⟨hc⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hX
  obtain ⟨P, -, -, hP, -, hb, -⟩ := FloerAnalysis.OneManifold.exists_arcs X
  rw [← TopManifold.boundary_eq_modelBoundary, ← hjb] at hb
  have : Finite Y := Set.finite_univ_iff.1
    (Finite.of_finite_image (f := j) (hP.subset (by rwa [image_univ])) hj.injective.injOn)
  have : T2Space Y := hj.t2Space
  obtain ⟨T, e, he, hT, hv⟩ := exists_curve_triangulation hX
    (f := fun v => j (TY.toHomeomorph (TY.complex.vertex v))) fun v w h => by
      have h' := congrFun (congrArg Subtype.val (TY.toHomeomorph.injective (hj.injective h))) w
      by_contra hne
      simp [vertex_apply, Ne.symm hne] at h'
  refine ⟨T, e, he, fun t => (hT t).trans ⟨?_, exists_eq_singleton TY⟩, fun y y' hy => ?_⟩
  · rintro ⟨v, rfl⟩
    exact TY.singleton_mem v
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨v, rfl⟩ := exists_eq_singleton TY hs
    have hyv : (y : Fin TY.numVertices → ℝ) v = 1 :=
      (Fintype.sum_eq_single v fun w hw => hys.2 w (by simpa using hw)).symm.trans hys.1.2
    rw [eq_vertex_of_apply_eq_one TY.complex hyv, ← hv]
    exact congrArg T.toHomeomorph (eq_vertex_of_apply_eq_one T.complex ((hy v).trans hyv))

end TriangulationB
