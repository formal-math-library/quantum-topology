/-
Lemmas only: the nodal curves of a scheme over a curve from a smooth domain.
-/
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.Walls.Degeneration

/-!
# Nodal curves over smooth ones

The nodal curves of a parameter lie over the curves from smooth domains to which their
normalisations are isomorphic.  A nodal curve lies over exactly one; there is none over a
transverse embedding or over a framing change, and exactly one, isolated, over a hyperbolic or
elliptic crossing.

## Main results

* `SkeinsOnBranes.WeightedScheme.exists_mem_nodalOver`.
* `SkeinsOnBranes.WeightedScheme.eq_of_mem_nodalOver`, `nodalOver_eq_empty`.
* `SkeinsOnBranes.WeightedScheme.nodalOver_eq_singleton`, with the two crossings.
* `SkeinsOnBranes.WeightedScheme.finite_nodalOver_crossing`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace NodalMap

variable {u v : NodalMap E X}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A curve without nodes is isomorphic to its normalisation. -/
theorem isomorphic_normalisation (h : u.nodes = ∅) : u.Isomorphic u.normalisation := by
  obtain ⟨e, he, hu, -⟩ := Isomorphic.refl u
  refine ⟨e, he, hu, ?_⟩
  show Sym2.map e '' (u.nodes : Set (Sym2 u.carrier)) =
    ((∅ : Finset (Sym2 u.carrier)) : Set (Sym2 u.carrier))
  simp [h]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A curve isomorphic to the normalisation of another has a biholomorphic domain with the same
map. -/
theorem Isomorphic.exists_of_normalisation (h : u.Isomorphic v.normalisation) :
    ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier,
      BorderedRiemannSurface.IsBiholomorphism e ∧ ∀ p, v.toFun (e p) = u.toFun p :=
  let ⟨e, he, hu, _⟩ := h
  ⟨e, he, hu⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
open Classical in
/-- One node which is elliptic or has a boundary point lowers the Euler characteristic by one. -/
theorem IsomorphicWithNodes.smoothedEuler_eq_sub_one {node : Sym2 u.carrier} (hn : u.nodes = ∅)
    (h : v.IsomorphicWithNodes u {node})
    (hnode : node.IsDiag ∨ ∃ x ∈ node, x ∈ (𝓡∂ 2).boundary u.carrier) :
    v.smoothedEuler = u.smoothedEuler - 1 := by
  rw [h.isomorphic.smoothedEuler_eq, smoothedEuler, smoothedEuler, hn, Finset.sum_empty, sub_zero,
    Finset.sum_singleton, if_neg]
  rintro ⟨hd, hi⟩
  rcases hnode with hd' | ⟨x, hx, hxb⟩
  · exact hd hd'
  · exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hi x hx) hxb

end NodalMap

namespace WeightedScheme

variable {B : BraneFamily σ IM M} {S : WeightedScheme B}
  {l : S.Param} {c c' cv : S.Point} {γ : ℝ → S.Param} {t₀ : ℝ}

/-- A nodal curve with its normalisation at the same parameter lies over a curve from a smooth
domain, of greater Euler characteristic. -/
theorem exists_mem_nodalOver (hc' : c' ∈ S.moduli l) (hn : (S.curve c').nodes ≠ ∅)
    (h : ∃ c ∈ S.moduli l, (S.curve c).Isomorphic (S.curve c').normalisation) :
    ∃ c ∈ S.moduli l, (S.curve c).nodes = ∅ ∧ c' ∈ S.nodalOver l c ∧
      (S.curve c').smoothedEuler < (S.curve c).smoothedEuler := by
  obtain ⟨c, hc, hiso⟩ := h
  exact ⟨c, hc, hiso.nodes_eq_empty_iff.2 rfl, ⟨hc', hn, hiso⟩,
    hiso.smoothedEuler_eq ▸ NodalMap.smoothedEuler_lt_normalisation hn⟩

/-- A nodal curve lies over one point only. -/
theorem eq_of_mem_nodalOver {c₁ c₂ : S.Point} (h₁ : c' ∈ S.nodalOver l c₁)
    (h₂ : c' ∈ S.nodalOver l c₂) : c₁ = c₂ :=
  S.curve_injective _ _ (h₁.2.2.trans h₂.2.2.symm)

/-- A node of a curve over `c` comes from two points of `c` with one image, both interior or both
on the boundary, and both one interior point on the Lagrangian if they are equal. -/
theorem exists_node_of_mem_nodalOver (h : c' ∈ S.nodalOver l c)
    {e : (S.curve c).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (S.curve c').carrier}
    (hu : ∀ p, (S.curve c').toFun (e p) = (S.curve c).toFun p) {x y : (S.curve c').carrier}
    (hxy : s(x, y) ∈ (S.curve c').nodes) :
    (S.curve c).toFun (e.symm x) = (S.curve c).toFun (e.symm y) ∧
      (e.symm x ∈ (𝓡∂ 2).interior (S.curve c).carrier ↔
        e.symm y ∈ (𝓡∂ 2).interior (S.curve c).carrier) ∧
      (e.symm x = e.symm y → e.symm x ∈ (𝓡∂ 2).interior (S.curve c).carrier ∧
        (S.curve c).toFun (e.symm x) ∈ range (B.map (S.time l))) := by
  obtain ⟨h1, h2, h3, -⟩ := (S.curve c').isNodeSet x y hxy
  simp only [← hu, e.apply_symm_apply, BorderedRiemannSurface.apply_mem_interior_iff]
  refine ⟨h1, h2, fun he => ?_⟩
  obtain rfl := e.symm.injective he
  exact ⟨h3 rfl, (S.isMapTo l c' h.1).2 x hxy⟩

/-- Over an embedding which is transverse off a set of boundary points there is no nodal
curve. -/
theorem nodalOver_eq_empty_of_isTransverseOff {Z : Set (S.curve c).carrier}
    (hZ : Z ⊆ (𝓡∂ 2).boundary (S.curve c).carrier) (hemb : (S.curve c).IsEmbedded)
    (htr : (S.curve c).IsTransverseOff B (S.time l) Z) : S.nodalOver l c = ∅ := by
  refine eq_empty_of_forall_notMem fun c' hc' => ?_
  obtain ⟨e, -, hu⟩ := hc'.2.2.exists_of_normalisation
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hc'.2.1
  induction q using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨h1, -, h3⟩ := exists_node_of_mem_nodalOver hc' hu hq
    obtain ⟨hi, hL⟩ := h3 (hemb.2.1 h1)
    exact (htr.2.2 _ ⟨hi, fun hz =>
      Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hi (hZ hz)⟩).1 hL

/-- Over a transverse embedding there is no nodal curve. -/
theorem nodalOver_eq_empty (hemb : (S.curve c).IsEmbedded)
    (htr : (S.curve c).IsTransverse B (S.time l)) : S.nodalOver l c = ∅ :=
  nodalOver_eq_empty_of_isTransverseOff (empty_subset _) hemb htr

/-- Over a framing change there is no nodal curve. -/
theorem nodalOver_framingChange (h : IsFramingChange B S.time S.curve S.moduli γ t₀ c) :
    S.nodalOver (γ t₀) c = ∅ := by
  obtain ⟨hemb, p, hp, ⟨htr, -⟩, -⟩ := h
  exact nodalOver_eq_empty_of_isTransverseOff (singleton_subset_iff.2 hp) hemb htr

/-- Over a return crossing there is no nodal curve. -/
theorem nodalOver_returnCrossing (h : IsReturnCrossing B S.time S.curve γ t₀ c) :
    S.nodalOver (γ t₀) c = ∅ := by
  obtain ⟨hemb, p, hp, w, -, -, -, htr, -⟩ := h
  exact nodalOver_eq_empty_of_isTransverseOff (singleton_subset_iff.2 hp) hemb htr

/-- If `node` is the only pair of points of the smooth curve `c` which can be a node, the curves
over `c` are the one isomorphic to `c` with that node. -/
theorem nodalOver_eq_singleton {node : Sym2 (S.curve c).carrier} (hn : (S.curve c).nodes = ∅)
    (hpair : ∀ x y, (S.curve c).toFun x = (S.curve c).toFun y →
      (x ∈ (𝓡∂ 2).interior (S.curve c).carrier ↔ y ∈ (𝓡∂ 2).interior (S.curve c).carrier) →
      (x = y → x ∈ (𝓡∂ 2).interior (S.curve c).carrier ∧
        (S.curve c).toFun x ∈ range (B.map (S.time l))) → s(x, y) = node)
    (hcv : cv ∈ S.moduli l)
    (hiso : (S.curve cv).IsomorphicWithNodes (S.curve c) {node}) :
    S.nodalOver l c = {cv} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨hcv, fun h => ?_, ?_⟩, fun c' hc' => ?_⟩
  · exact Finset.singleton_ne_empty node (hiso.isomorphic.nodes_eq_empty_iff.1 h)
  · exact (NodalMap.isomorphic_normalisation hn).trans hiso.isomorphic.normalisation.symm
  · refine S.curve_injective c' cv (NodalMap.Isomorphic.trans ?_ hiso.isomorphic.symm)
    obtain ⟨e, he, hu⟩ := hc'.2.2.exists_of_normalisation
    refine ⟨e.symm, he.symm, fun p => ?_, ?_⟩
    · show (S.curve c).toFun (e.symm p) = (S.curve c').toFun p
      rw [← hu, e.apply_symm_apply]
    · show Sym2.map e.symm '' ((S.curve c').nodes : Set (Sym2 (S.curve c').carrier)) =
        (({node} : Finset (Sym2 (S.curve c).carrier)) : Set (Sym2 (S.curve c).carrier))
      rw [Finset.coe_singleton, eq_singleton_iff_nonempty_unique_mem, image_nonempty,
        Finset.coe_nonempty]
      refine ⟨Finset.nonempty_iff_ne_empty.2 hc'.2.1, forall_mem_image.2 fun q hq => ?_⟩
      induction q using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨h1, h2, h3⟩ := exists_node_of_mem_nodalOver hc' hu (Finset.mem_coe.1 hq)
        rw [Sym2.map_mk]
        exact hpair _ _ h1 h2 h3

/-- Over a transverse curve injective but for the pair `p, q` there is only the curve with that
node. -/
theorem nodalOver_eq_singleton_of_doublePoint {p q : (S.curve c).carrier}
    (hn : (S.curve c).nodes = ∅) (htr : (S.curve c).IsTransverse B (S.time l))
    (hcoll : ∀ x y, (S.curve c).toFun x = (S.curve c).toFun y → x = y ∨ s(x, y) = s(p, q))
    (hcv : cv ∈ S.moduli l)
    (hiso : (S.curve cv).IsomorphicWithNodes (S.curve c) {s(p, q)}) :
    S.nodalOver l c = {cv} :=
  nodalOver_eq_singleton hn (fun x y hxy _ hd => (hcoll x y hxy).resolve_left fun h =>
    (htr.2.2 x ⟨(hd h).1, notMem_empty x⟩).1 (hd h).2) hcv hiso

/-- Over an embedding which is transverse but for one point `p` there is only the curve with the
elliptic node at `p`. -/
theorem nodalOver_eq_singleton_of_touchingPoint {p : (S.curve c).carrier}
    (hemb : (S.curve c).IsEmbedded) (htr : (S.curve c).IsTransverseOff B (S.time l) {p})
    (hcv : cv ∈ S.moduli l)
    (hiso : (S.curve cv).IsomorphicWithNodes (S.curve c) {s(p, p)}) :
    S.nodalOver l c = {cv} := by
  refine nodalOver_eq_singleton hemb.1 (fun x y hxy _ hd => ?_) hcv hiso
  obtain rfl := hemb.2.1 hxy
  rw [show x = p from by_contra fun hx => (htr.2.2 x ⟨(hd rfl).1, hx⟩).1 (hd rfl).2]

/-- Over a hyperbolic crossing there is one nodal curve, and it is isolated. -/
theorem exists_nodalOver_hyperbolicCrossing
    (h : IsHyperbolicCrossing B S.time S.curve S.moduli S.weight γ t₀ c)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : ∃ cv, S.nodalOver (γ t₀) c = {cv} ∧
      ∃ U, IsOpen U ∧ cv ∈ U ∧ U ∩ S.moduli (γ t₀) ⊆ {cv} := by
  obtain ⟨hn, -, htr, p, q, -, -, -, hcoll, -, hdeg⟩ := h
  obtain ⟨cv, hiso, -, hmem, hU⟩ := exists_nodal_of_isStandardDegeneration hdeg ht₀ hn
  exact ⟨cv, nodalOver_eq_singleton_of_doublePoint hn htr (fun x y => (hcoll x y).1) hmem.1 hiso,
    hU⟩

/-- Over an elliptic crossing there is one nodal curve, and it is isolated. -/
theorem exists_nodalOver_ellipticCrossing
    (h : IsEllipticCrossing B S.time S.curve S.moduli S.weight γ t₀ c) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ cv, S.nodalOver (γ t₀) c = {cv} ∧
      ∃ U, IsOpen U ∧ cv ∈ U ∧ U ∩ S.moduli (γ t₀) ⊆ {cv} := by
  obtain ⟨hemb, p, -, -, htr, -, hdeg⟩ := h
  obtain ⟨cv, hiso, -, hmem, hU⟩ := exists_nodal_of_isStandardDegeneration hdeg ht₀ hemb.1
  exact ⟨cv, nodalOver_eq_singleton_of_touchingPoint hemb htr hmem.1 hiso, hU⟩

/-- The nodal curves over a crossing are finitely many and isolated. -/
theorem finite_nodalOver_crossing (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h : S.IsCrossing γ t₀ c) :
    (S.nodalOver (γ t₀) c).Finite ∧
      ∀ c' ∈ S.nodalOver (γ t₀) c, ∃ U, IsOpen U ∧ c' ∈ U ∧ U ∩ S.moduli (γ t₀) ⊆ {c'} := by
  suffices S.nodalOver (γ t₀) c = ∅ ∨
      ∃ cv, S.nodalOver (γ t₀) c = {cv} ∧
      ∃ U, IsOpen U ∧ cv ∈ U ∧ U ∩ S.moduli (γ t₀) ⊆ {cv} by
    rcases this with h | ⟨cv, h, U, hU, hcv, hUc⟩
    · simp [h]
    · rw [h]
      refine ⟨finite_singleton cv, fun c' hc' => ?_⟩
      obtain rfl : c' = cv := hc'
      exact ⟨U, hU, hcv, hUc⟩
  rcases h with h | h | h | h
  · exact Or.inr (exists_nodalOver_hyperbolicCrossing h ht₀)
  · exact Or.inr (exists_nodalOver_ellipticCrossing h ht₀)
  · exact Or.inl (nodalOver_framingChange h)
  · exact Or.inl (nodalOver_returnCrossing h)

end WeightedScheme

end SkeinsOnBranes

end
