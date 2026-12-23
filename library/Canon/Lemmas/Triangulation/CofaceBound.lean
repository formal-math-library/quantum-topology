/-
At most two top simplices on a simplex of codimension one of a triangulated manifold.
-/
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.OrientationSignUnique
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Triangulation.FundamentalClass

/-!
# A simplex of codimension one lies on at most two top simplices

Let `T` be a triangulation of a Hausdorff manifold `M` without boundary, and let signs on the
`(d + 1)`-simplices of `T` be given whose signed sum is a fundamental cycle of `M`.  Then every
`d`-simplex `t` of `T` lies on at most two `(d + 1)`-simplices.

If `t` were a face of three of them, `s₁`, `s₂` and `s₃`, a combination `c` of `s₁` and `s₂`
would have a boundary that misses a neighbourhood `N` of the barycentre of `t`.  Such a chain
represents the orientation at all points of `N` or at none; `c` represents it at the points of
`N` inside `s₁`, where the fundamental cycle is homologous to a multiple of `s₁`, and it cannot
represent it at the points of `N` inside `s₃`, which it misses.

* `TriangulationB.Orientation.natCard_cofaces_le_two`: the bound.
-/

open scoped Manifold Topology
open Module AlgebraicTopology

namespace TriangulationB

section Space

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The continuous map under the singular simplex of a simplex of a triangulation. -/
theorem Simplex.toMap_toSSet (s : T.Simplex d) : SingularSimplex.toMap s.toSSet = s.toSingular :=
  SingularSimplex.toMap_ofMap s.toSingular

/-- A `d`-simplex contained in a `(d + 1)`-simplex is one of its faces. -/
theorem Simplex.exists_face_eq {t : T.Simplex d} {s : T.Simplex (d + 1)} (h : t.1 ⊆ s.1) :
    ∃ i, s.face i = t := by
  classical
  have hne : (s.1 \ t.1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset h, s.2.2, t.2.2]
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_sdiff] at hv
  obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = v := by
    have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hv.1)
    exact this
  refine ⟨i, Subtype.ext (Finset.eq_of_subset_of_card_le
    (fun w hw => Finset.mem_erase.2 ⟨fun e => hv.2 (by rw [← e]; exact hw), h hw⟩) ?_).symm⟩
  show (s.face i).1.card ≤ t.1.card
  rw [(s.face i).2.2, t.2.2]

/-- The faces of a simplex are distinct. -/
theorem Simplex.face_injective (s : T.Simplex (d + 1)) : Function.Injective s.face := by
  classical
  intro i j hij
  have h : s.1.erase (s.vertex i) = s.1.erase (s.vertex j) := congrArg Subtype.val hij
  exact s.vertex.injective ((Finset.erase_inj s.1 (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).1 h)

/-- The `i`-th face of a simplex of a triangulation, as a singular simplex, is the restriction
of the simplex to the `i`-th face of the standard simplex. -/
theorem Simplex.toSingular_map_succAbove (s : T.Simplex (d + 1)) (i : Fin (d + 2))
    (y : stdSimplex ℝ (Fin (d + 1))) :
    s.toSingular (stdSimplex.map (Fin.succAbove i) y) = (s.face i).toSingular y := by
  simp only [Simplex.toSingular, ContinuousMap.coe_mk]
  congr 2
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => (stdSimplex.map f y : Fin T.numVertices → ℝ))
    (funext fun j => (s.face_vertex i j).symm)

/-- Every neighbourhood of a point of a simplex contains a point of the simplex none of whose
barycentric coordinates vanishes. -/
theorem Simplex.exists_toSingular_mem_of_mem_nhds (s : T.Simplex d)
    (p : stdSimplex ℝ (Fin (d + 1))) {N : Set X} (hN : N ∈ 𝓝 (s.toSingular p)) :
    ∃ b : stdSimplex ℝ (Fin (d + 1)), (∀ j, b j ≠ 0) ∧ s.toSingular b ∈ N := by
  let β : stdSimplex ℝ (Fin (d + 1)) := stdSimplex.barycenter
  have hε0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 1) := fun n => by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let q : ℕ → stdSimplex ℝ (Fin (d + 1)) := fun n =>
    ⟨(1 - 1 / ((n : ℝ) + 1)) • p.1 + (1 / ((n : ℝ) + 1)) • β.1,
      convex_stdSimplex ℝ (Fin (d + 1)) p.2 β.2 (hε1 n) (hε0 n).le (by ring)⟩
  have hq : Filter.Tendsto q Filter.atTop (𝓝 p) := by
    rw [tendsto_subtype_rng]
    have hε := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h : Filter.Tendsto
        (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) • p.1 + (1 / ((n : ℝ) + 1)) • β.1)
        Filter.atTop (𝓝 ((1 - 0 : ℝ) • p.1 + (0 : ℝ) • β.1)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hε).smul_const p.1).add (hε.smul_const β.1)
    rwa [sub_zero, one_smul, zero_smul, add_zero] at h
  obtain ⟨n, hn⟩ := ((s.toSingular.continuous.tendsto p).comp hq).eventually_mem hN |>.exists
  refine ⟨q n, fun j => ?_, hn⟩
  have hj : (q n) j = (1 - 1 / ((n : ℝ) + 1)) * p j + 1 / ((n : ℝ) + 1) * β j := rfl
  have hβ : 0 < β j := by
    show 0 < ((Fintype.card (Fin (d + 1)) : ℝ))⁻¹
    positivity
  have hp : 0 ≤ p j := p.2.1 j
  rw [hj]
  have := mul_nonneg (hε1 n) hp
  have := mul_pos (hε0 n) hβ
  linarith

/-- Every neighbourhood of a point of a face of a simplex contains a point of the simplex none
of whose barycentric coordinates vanishes. -/
theorem Simplex.exists_toSingular_mem_of_face (s : T.Simplex (d + 1)) (i : Fin (d + 2))
    (y : stdSimplex ℝ (Fin (d + 1))) {N : Set X} (hN : N ∈ 𝓝 ((s.face i).toSingular y)) :
    ∃ b : stdSimplex ℝ (Fin (d + 2)), (∀ j, b j ≠ 0) ∧ s.toSingular b ∈ N :=
  s.exists_toSingular_mem_of_mem_nhds _ (by rwa [s.toSingular_map_succAbove])

/-- The signed sum of the simplices of an oriented triangulation is homologous, relative to the
complement of a point of a simplex `s` none of whose barycentric coordinates vanishes, to `s`
with its sign. -/
theorem Orientation.homologousRel_singularChain_single_of_ne_zero (oT : T.Orientation d)
    (s : T.Simplex d) {b : stdSimplex ℝ (Fin (d + 1))} (hb : ∀ i, b i ≠ 0) :
    HomologousRel {s.toSingular b}ᶜ oT.singularChain
      (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ)) := by
  classical
  have hrest : ∑ t ∈ Finset.univ.erase s, Finsupp.single t.toSSet ((oT.sign t : ℤˣ) : ℤ) ∈
      singularChainsIn X {s.toSingular b}ᶜ d := by
    refine Submodule.sum_mem _ fun t ht => ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact (Finset.mem_erase.1 ht).1 (Simplex.eq_of_toSingular_eq hb hy)
  refine ⟨0, _, Submodule.neg_mem _ hrest, ?_⟩
  rw [map_zero, Orientation.singularChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  abel

end Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {T : TriangulationB M} {d : ℕ}

/-- **A simplex of codimension one lies on at most two top simplices.**  Let `T` be a
triangulation of a Hausdorff manifold without boundary, with signs on its `(d + 1)`-simplices
whose signed sum is a fundamental cycle of the manifold.  Then every `d`-simplex of `T` is
contained in at most two `(d + 1)`-simplices. -/
theorem Orientation.natCard_cofaces_le_two (oT : T.Orientation (d + 1))
    (h : Manifold.IsFundamentalCycle o oT.singularChain) (t : T.Simplex d) :
    Nat.card {s : T.Simplex (d + 1) // t.1 ⊆ s.1} ≤ 2 := by
  classical
  by_contra hcard
  have := Fintype.ofFinite {s : T.Simplex (d + 1) // t.1 ⊆ s.1}
  rw [not_le, Nat.card_eq_fintype_card] at hcard
  obtain ⟨⟨s₁, h₁⟩, ⟨s₂, h₂⟩, ⟨s₃, h₃⟩, h12, h13, h23⟩ := Fintype.two_lt_card_iff.1 hcard
  replace h12 : s₁ ≠ s₂ := fun e => h12 (Subtype.ext e)
  replace h13 : s₁ ≠ s₃ := fun e => h13 (Subtype.ext e)
  replace h23 : s₂ ≠ s₃ := fun e => h23 (Subtype.ext e)
  obtain ⟨i₁, hi₁⟩ := Simplex.exists_face_eq h₁
  obtain ⟨i₂, hi₂⟩ := Simplex.exists_face_eq h₂
  obtain ⟨i₃, hi₃⟩ := Simplex.exists_face_eq h₃
  have hb₀ : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hint : ∀ y : M, I.IsInteriorPoint y := fun y => BoundarylessManifold.isInteriorPoint
  -- the other `d`-simplices form a closed set that misses the barycentre of `t`
  let K : Set M := ⋃ t' ∈ (Finset.univ.erase t : Finset (T.Simplex d)), Set.range t'.toSingular
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t' _ =>
    (isCompact_range t'.toSingular.continuous).isClosed
  have hxK : t.toSingular stdSimplex.barycenter ∉ K := by
    intro hx
    obtain ⟨t', ht', y, hy⟩ := Set.mem_iUnion₂.1 hx
    exact (Finset.mem_erase.1 ht').1 (Simplex.eq_of_toSingular_eq hb₀ hy)
  obtain ⟨N, hN, hNK, -, -, hprop⟩ := Manifold.exists_nhds_isLocalCycleAt o h.1
    (hint (t.toSingular stdSimplex.barycenter)) (hK.isOpen_compl.mem_nhds hxK)
  -- points of the neighbourhood inside `s₁` and inside `s₃`
  obtain ⟨b₁, hb₁, hy₁⟩ := s₁.exists_toSingular_mem_of_face i₁ stdSimplex.barycenter
    (by rw [hi₁]; exact hN)
  obtain ⟨b₃, hb₃, hy₃⟩ := s₃.exists_toSingular_mem_of_face i₃ stdSimplex.barycenter
    (by rw [hi₃]; exact hN)
  -- a combination of `s₁` and `s₂` in whose boundary `t` cancels
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℤ,
      (-1 : ℤ) ^ (i₁ : ℕ) * ((oT.sign s₁ : ℤˣ) : ℤ) + (-1) ^ (i₂ : ℕ) * e₂ = 0 := by
    refine ⟨-((-1) ^ (i₁ : ℕ) * (-1) ^ (i₂ : ℕ) * ((oT.sign s₁ : ℤˣ) : ℤ)), ?_⟩
    have h2 : ((-1 : ℤ) ^ (i₂ : ℕ)) * ((-1) ^ (i₂ : ℕ)) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-((-1 : ℤ) ^ (i₁ : ℕ) * ((oT.sign s₁ : ℤˣ) : ℤ))) * h2
  have hface : ∀ (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (a : ℤ), s.face i ≠ t →
      Finsupp.single (s.face i).toSSet a ∈ singularChainsIn M Nᶜ d := by
    intro s i a hne
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    rw [Simplex.toMap_toSSet] at hy
    exact hNK hy (Set.mem_iUnion₂.2
      ⟨s.face i, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, y, rfl⟩)
  have hbd : ∀ (s : T.Simplex (d + 1)) (a : ℤ),
      singularChainBoundary M (d + 1) (Finsupp.single s.toSSet a) =
        ∑ i : Fin (d + 2), Finsupp.single (s.face i).toSSet ((-1) ^ (i : ℕ) * a) := by
    intro s a
    rw [singularChainBoundary_single_eq_sum_single]
    exact Finset.sum_congr rfl fun i _ => by rw [Simplex.toSSet_δ]
  have hc : singularChainBoundary M (d + 1)
      (Finsupp.single s₁.toSSet ((oT.sign s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂) ∈
      singularChainsIn M Nᶜ d := by
    rw [map_add, hbd, hbd, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase Finset.univ
        (fun i => Finsupp.single (s₂.face i).toSSet ((-1) ^ (i : ℕ) * e₂)) (Finset.mem_univ i₂),
      hi₁, hi₂, add_add_add_comm, ← Finsupp.single_add, he₂, Finsupp.single_zero, zero_add]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => hface s₁ i _ fun e => ?_)
      (Submodule.sum_mem _ fun i hi => hface s₂ i _ fun e => ?_)
    · exact (Finset.mem_erase.1 hi).1 (s₁.face_injective (e.trans hi₁.symm))
    · exact (Finset.mem_erase.1 hi).1 (s₂.face_injective (e.trans hi₂.symm))
  -- the combination represents the orientation at the point inside `s₁`
  have hloc₁ : Manifold.IsLocalCycleAt o
      (Finsupp.single s₁.toSSet ((oT.sign s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂)
      (s₁.toSingular b₁) := by
    have hz : Manifold.IsLocalCycleAt o oT.singularChain (s₁.toSingular b₁) :=
      h.2.2 _ (hint _)
    refine (hz.of_homologousRel
      (oT.homologousRel_singularChain_single_of_ne_zero s₁ hb₁)).of_homologousRel
      ⟨0, Finsupp.single s₂.toSSet e₂, ?_, ?_⟩
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
      rw [Simplex.toMap_toSSet] at hy
      exact h12 (Simplex.eq_of_toSingular_eq hb₁ hy).symm
    · rw [map_zero]
      abel
  -- hence at the point inside `s₃`, which it misses
  have hloc₃ := hprop _ hc _ hy₁ _ hy₃ hloc₁
  refine Manifold.IsLocalCycleAt.not_homologousRel_zero h.1 (hint _) hloc₃
    ⟨0, -(Finsupp.single s₁.toSSet ((oT.sign s₁ : ℤˣ) : ℤ) + Finsupp.single s₂.toSSet e₂),
      ?_, ?_⟩
  · refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
      rw [Simplex.toMap_toSSet] at hy
      exact h13 (Simplex.eq_of_toSingular_eq hb₃ hy)
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
      rw [Simplex.toMap_toSSet] at hy
      exact h23 (Simplex.eq_of_toSingular_eq hb₃ hy)
  · rw [map_zero]
    abel

end TriangulationB
