/-
The exterior of a family of tubes in the 3-sphere.
-/
import Canon.Knot.AdaptedExterior
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Adapted exteriors are compact 3-manifolds

The complement in the 3-sphere of the open unit disc bundles of disjoint tubes `ν i` is a compact
3-manifold. The boundary is made of the tori `ν i (z, w)`, `‖w‖ = 1`, and the part of the tube
with `1 ≤ ‖w‖ < 2` is an open collar of its torus.

## Main results

* `SkeinStructure.Tubes.exists_isOpenEmbedding_collar`
* `SkeinStructure.Tubes.isTopologicalManifold_exterior`
* `SkeinStructure.Tubes.boundary_exterior`
* `SkeinStructure.isTopologicalManifold_exterior`: the same for an exterior adapted to a surface.
-/

open scoped Manifold unitInterval
open Metric Set Topology

namespace SkeinStructure.Tubes

variable {n : ℕ} {ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

section

variable (hν : ∀ i, IsOpenEmbedding (ν i))
  (hdisj : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
  (hE : E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ)

include hν hE in
/-- The exterior of the tubes is closed. -/
theorem isClosed_exterior : IsClosed E := by
  rw [hE]
  exact (isOpen_iUnion fun i => (hν i).isOpenMap _
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).isClosed_compl

include hν hdisj hE in
/-- A point of a tube is in the exterior exactly when it is at least one away from the core. -/
theorem mem_exterior_iff (i : Fin n) (p : Circle × ℂ) : ν i p ∈ E ↔ 1 ≤ ‖p.2‖ := by
  rw [hE, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h => not_lt.1 fun hp => h i ⟨p, hp, rfl⟩, fun hp j ⟨q, hq, hqp⟩ => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact not_lt.2 hp ((hν j).injective hqp ▸ hq)
  · exact disjoint_left.1 (hdisj hji) (mem_range_self q) (hqp ▸ mem_range_self p)

include hν hdisj hE in
/-- The part `1 ≤ ‖w‖ < 2` of a tube is an open collar of its torus in the exterior. -/
theorem exists_isOpenEmbedding_collar (i : Fin n) :
    ∃ c : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} → E, IsOpenEmbedding c ∧
      range c = Subtype.val ⁻¹' (ν i '' {p | ‖p.2‖ < 2}) ∧
      ∀ p, (c p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        ν i (p.1.1.1, ((1 + p.1.2 : ℝ) : ℂ) * p.1.1.2) := by
  let g : (Circle × Circle) × I → Circle × ℂ := fun p => (p.1.1, ((1 + p.2 : ℝ) : ℂ) * p.1.2)
  have hnorm : ∀ p, ‖(g p).2‖ = 1 + p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [p.2.2.1])]
  have hgc : Continuous g := by fun_prop
  have hgi : Function.Injective g := fun p q h => by
    have ht : p.2 = q.2 := Subtype.ext <| add_left_cancel <| (hnorm p).symm.trans <|
      (congrArg (fun x => ‖x.2‖) h).trans (hnorm q)
    have hb : (p.1.2 : ℂ) = q.1.2 := by
      have h2 : ((1 + p.2 : ℝ) : ℂ) * (p.1.2 : ℂ) = ((1 + q.2 : ℝ) : ℂ) * (q.1.2 : ℂ) :=
        congrArg Prod.snd h
      rw [ht] at h2
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [q.2.2.1])) h2
    exact Prod.ext (Prod.ext (congrArg Prod.fst h :) (Circle.coe_inj.1 hb)) ht
  refine ⟨fun p => ⟨ν i (g p), (mem_exterior_iff hν hdisj hE i _).2
    (by rw [hnorm]; linarith [p.1.2.2.1])⟩, ?_⟩
  have hemb : IsEmbedding fun p : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} => ν i (g p) :=
    (hν i).isEmbedding.comp ((hgc.isClosedEmbedding hgi).isEmbedding.comp IsEmbedding.subtypeVal)
  have hrange : range (fun p : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} =>
      (⟨ν i (g p), (mem_exterior_iff hν hdisj hE i _).2
        (by rw [hnorm]; linarith [p.1.2.2.1])⟩ : E)) =
      Subtype.val ⁻¹' (ν i '' {p | ‖p.2‖ < 2}) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨g p, ?_, rfl⟩
      show ‖(g p).2‖ < 2
      rw [hnorm]
      linarith [lt_of_le_of_ne p.1.2.2.2 (Subtype.coe_injective.ne p.2)]
    · rintro ⟨⟨a, w⟩, (hw : ‖w‖ < 2), hx⟩
      have hw1 : (1 : ℝ) ≤ ‖w‖ :=
        (mem_exterior_iff hν hdisj hE i (a, w)).1 (hx.symm ▸ x.2)
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw1; linarith
      let b : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hw0])⟩
      refine ⟨⟨((a, b), ⟨‖w‖ - 1, by linarith, by linarith⟩),
        fun h => ?_⟩, Subtype.ext ?_⟩
      · have : ‖w‖ - 1 = (1 : ℝ) := congrArg Subtype.val h
        linarith
      · show ν i (g ((a, b), _)) = x
        rw [← hx]
        refine congrArg (ν i) (Prod.ext rfl ?_)
        show ((1 + (‖w‖ - 1) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
        rw [add_sub_cancel, mul_div_cancel₀ _ (by simpa using hw0)]
  exact ⟨⟨hemb.codRestrict _ _, hrange ▸ ((hν i).isOpenMap _
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).preimage
      continuous_subtype_val⟩, hrange, fun p => rfl⟩

include hν in
/-- The closed unit disc bundles are closed. -/
theorem isClosed_iUnion_image_closedBall :
    IsClosed (⋃ i, ν i '' {p | ‖p.2‖ ≤ 1}) := by
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  have : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by ext; simp
  rw [this]
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).image (hν i).continuous

include hE in
/-- Off the closed unit disc bundles one is in the exterior. -/
theorem compl_closedBundle_subset : (⋃ i, ν i '' {p | ‖p.2‖ ≤ 1})ᶜ ⊆ E := by
  rw [hE, compl_subset_compl]
  exact iUnion_mono fun i => image_mono fun p (hp : ‖p.2‖ < 1) => hp.le

include hν hdisj hE in
/-- A point of the exterior is on one of the tori or off the closed unit disc bundles. -/
theorem exists_eq_or_mem_compl {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ E) :
    (∃ i p, ‖p.2‖ = 1 ∧ ν i p = x) ∨ x ∈ (⋃ i, ν i '' {p | ‖p.2‖ ≤ 1})ᶜ := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 h)
  exact ⟨i, p, le_antisymm hp ((mem_exterior_iff hν hdisj hE i p).1 hx), rfl⟩

include hν hdisj hE in
/-- The exterior of the tubes is a 3-manifold. -/
theorem isTopologicalManifold_exterior : TopManifold.IsTopologicalManifold 3 E := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  rcases exists_eq_or_mem_compl hν hdisj hE x.2 with ⟨i, p, hp, hx⟩ | hx
  · obtain ⟨c, hc, hrange, -⟩ := exists_isOpenEmbedding_collar hν hdisj hE i
    have hmem : x ∈ range c := hrange ▸ ⟨p, show ‖p.2‖ < 2 by linarith, hx⟩
    obtain ⟨q, rfl⟩ := hmem
    have hM : TopManifold.IsTopologicalManifold 3 ↥{p : (Circle × Circle) × I | p.2 ≠ 1} :=
      (TopManifold.isTopologicalManifold_torus.prod_one
        TopManifold.isTopologicalManifold_unitInterval).of_isOpen
        (isOpen_compl_singleton.preimage continuous_snd)
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart q
    have : Nonempty ↥{p : (Circle × Circle) × I | p.2 ≠ 1} := ⟨q⟩
    exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans Φ, by
      simp [hc.toOpenPartialHomeomorph_left_inv, hΦ]⟩
  · have hU := (isClosed_iUnion_image_closedBall hν).isOpen_compl
    have hf : IsOpenEmbedding (inclusion (compl_closedBundle_subset hE)) :=
      IsOpenEmbedding.inclusion _ (hU.preimage continuous_subtype_val)
    obtain ⟨Φ, hΦ⟩ := ((TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
      (n := 3) (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).of_isOpen hU).exists_halfSpace_chart
        ⟨x, hx⟩
    have : Nonempty ↥(⋃ i, ν i '' {p | ‖p.2‖ ≤ 1})ᶜ := ⟨⟨x, hx⟩⟩
    have hx' : inclusion (compl_closedBundle_subset hE) ⟨x, hx⟩ = x := rfl
    refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨⟨_, hx'⟩, ?_⟩
    rw [mem_preimage, ← hx', IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ

include hν hdisj hE in
/-- The boundary of the exterior of the tubes is the union of their tori. -/
theorem boundary_exterior :
    TopManifold.boundary 3 E =
      {x : E | ∃ i p, ‖p.2‖ = 1 ∧ ν i p = (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} := by
  ext x
  constructor
  · intro hb
    refine (exists_eq_or_mem_compl hν hdisj hE x.2).resolve_right fun hx => ?_
    have hU := (isClosed_iUnion_image_closedBall hν).isOpen_compl
    have hf : IsOpenEmbedding (inclusion (compl_closedBundle_subset hE)) :=
      IsOpenEmbedding.inclusion _ (hU.preimage continuous_subtype_val)
    have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hf ⟨x, hx⟩).1 hb
    rw [TopManifold.boundary_subtype_of_isOpen hU,
      TopManifold.boundary_eq_empty_of_chartedSpace] at h
    exact h
  · rintro ⟨i, ⟨a, w⟩, (hw : ‖w‖ = 1), hx⟩
    obtain ⟨c, hc, -, happ⟩ := exists_isOpenEmbedding_collar hν hdisj hE i
    let q : ↥{p : (Circle × Circle) × I | p.2 ≠ 1} :=
      ⟨((a, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), 0), zero_ne_one⟩
    have hq : c q = x := Subtype.ext (by rw [happ, ← hx]; simp [q])
    rw [← hq, TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
      TopManifold.boundary_subtype_of_isOpen (U := {p : (Circle × Circle) × I | p.2 ≠ 1})
        (isOpen_compl_singleton.preimage continuous_snd), mem_preimage,
      TopManifold.boundary_torus_prod_unitInterval]
    exact Or.inl rfl

end

end SkeinStructure.Tubes

namespace SkeinStructure

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- An exterior adapted to a surface is compact. -/
theorem compactSpace_exterior (h : L.IsExteriorAdaptedTo F E) : CompactSpace E := by
  obtain ⟨ν, hν, -, -, -, hE⟩ := h
  exact isCompact_iff_compactSpace.1 (Tubes.isClosed_exterior hν hE).isCompact

/-- An exterior adapted to a surface is a 3-manifold. -/
theorem isTopologicalManifold_exterior (h : L.IsExteriorAdaptedTo F E) :
    TopManifold.IsTopologicalManifold 3 E := by
  obtain ⟨ν, hν, -, hdisj, -, hE⟩ := h
  exact Tubes.isTopologicalManifold_exterior hν hdisj hE

/-- For the tori of `SkeinStructure.exists_boundaryTori`, the boundary of the exterior is their
union. -/
theorem Tubes.boundary_eq_iUnion_range
    {ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ i, IsOpenEmbedding (ν i))
    (hdisj : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hE : E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ) {T : Fin n → C(Circle × Circle, E)}
    (hT : ∀ i p, (T i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν i (p.1, (p.2 : ℂ))) :
    TopManifold.boundary 3 E = ⋃ i, range (T i) := by
  rw [Tubes.boundary_exterior hν hdisj hE]
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_range]
  refine exists_congr fun i => ⟨fun ⟨⟨a, w⟩, hw, hx⟩ =>
    ⟨(a, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext ((hT i _).trans hx)⟩,
    fun ⟨p, hp⟩ => ⟨(p.1, (p.2 : ℂ)), Circle.norm_coe _, by rw [← hT, hp]⟩⟩

end SkeinStructure
