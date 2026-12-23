/-
The Ptolemy variety of a triangulated compact manifold parametrises decorated representations.
-/
import Canon.Lemmas.Ptolemy.DecorationCoordinates

/-!
# The Ptolemy variety of a triangulated manifold

For an ordered triangulation of a compact connected manifold with collapsed boundary, every
collapsed point a vertex and possibly vertices over interior points, the points of the Ptolemy
variety correspond to the classes of generic decorated representations, which are unipotent on
the boundary.

## Main results

* `TetrahedralGluing.finite_of_compactSpace`: a compact glued space has finitely many tetrahedra.
* `TetrahedralGluing.exists_isUnipotentOn_hasCoordinates`: every point is the coordinates of one.
* `TetrahedralGluing.equivalent_of_hasCoordinates`: and of only one class.
-/

noncomputable section

open Set Topology TetrahedralGluing Ptolemy
open scoped Manifold unitInterval

universe u v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

lemma finite_of_compactSpace [CompactSpace g.space] : Finite τ := by
  classical
  let P : g.space → Option (Σ _ : τ, stdSimplex ℝ (Fin 4)) := Quot.lift
    (fun z => if ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 0 then some z else none)
    fun x y ⟨a, ha, _, hc⟩ => by
      rw [if_neg fun h => h a ha,
        if_neg fun h => h (g.vertexMap (x.1, a) a) ((hc a).trans ha)]
  let S : Set g.space := range fun t => Quot.mk g.Glued ⟨t, simplexCentre⟩
  let U : Option τ → Set g.space := fun o => o.elim Sᶜ fun t => {p | (P p).map Sigma.fst = some t}
  have hP : ∀ t, P (Quot.mk g.Glued ⟨t, simplexCentre⟩) = some ⟨t, simplexCentre⟩ := fun t =>
    if_pos fun _ => show (1 : ℝ) / 4 ≠ 0 by norm_num
  have hU : ∀ o, IsOpen (U o) := by
    rintro (_ | t)
    · refine isOpen_compl_iff.2 ?_
      rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
      intro t
      refine ((Set.finite_singleton simplexCentre).subset ?_).isClosed
      rintro x ⟨t', he⟩
      have h2 := (congrArg P he).symm.trans (hP t')
      simp only [P] at h2
      split_ifs at h2
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1 (Option.some.inj h2)
      rfl
    · rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
      intro t'
      have e : (Sigma.mk (β := fun _ : τ => ↥(stdSimplex ℝ (Fin 4))) t' ⁻¹'
          (Quot.mk g.Glued ⁻¹' U (some t))) =
          (⋂ i, {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) i ≠ 0}) ∩ {_x | t' = t} := by
        ext x
        simp only [mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq, U, P, Option.elim_some]
        split_ifs with hx <;> simp [hx]
      rw [e]
      exact (isOpen_iInter_of_finite fun i => isOpen_ne_fun
        ((continuous_apply i).comp continuous_subtype_val) continuous_const).inter isOpen_const
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU fun p _ => by
    by_cases hp : p ∈ S
    · obtain ⟨t, rfl⟩ := hp
      exact mem_iUnion.2 ⟨some t, congrArg (Option.map Sigma.fst) (hP t)⟩
    · exact mem_iUnion.2 ⟨none, hp⟩
  refine Finite.of_injective (fun t => (⟨some t, ?_⟩ : s)) fun a b h => by simpa using h
  obtain ⟨o, ho, hmem⟩ := mem_iUnion₂.1 (hs (mem_univ (Quot.mk g.Glued ⟨t, simplexCentre⟩)))
  rcases o with _ | t'
  · exact absurd ⟨t, rfl⟩ hmem
  · obtain rfl : t = t' :=
      Option.some_inj.1 ((congrArg (Option.map Sigma.fst) (hP t)).symm.trans hmem)
    exact ho

end TetrahedralGluing

namespace Ptolemy.DecoratedRepresentation

variable {τ : Type v} {g : TetrahedralGluing τ} {Y : Type u} [TopologicalSpace Y]
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ} {d d' : DecoratedRepresentation g ι y₀ n}

lemma eq_of_hasCoordinates [PathConnectedSpace Y] {c c' : τ → Index n → ℂ}
    (h : d.HasCoordinates c) (h' : d.HasCoordinates c') : c = c' := by
  funext t p
  let ξ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (ι (g.centre t)))
  rw [hasCoordinates_iff.1 h t ξ p, hasCoordinates_iff.1 h' t ξ p]

/-- **The Ptolemy coordinates of a decoration are well defined**: for every decoration, generic or
not, the determinants are the same for all lifts and all representatives. -/
theorem existsUnique_hasCoordinates [PathConnectedSpace Y] (d : DecoratedRepresentation g ι y₀ n) :
    ∃! c, d.HasCoordinates c :=
  existsUnique_of_exists_of_unique
    ⟨fun t p => cosetDet (d.coset t (.mk (PathConnectedSpace.somePath y₀ (ι (g.centre t))))) p.1,
      hasCoordinates_iff.2 fun t ξ p => cosetDet_coset_congr t _ ξ p.2.1⟩
    fun _ _ => eq_of_hasCoordinates

lemma Equivalent.hasCoordinates_iff (h : d.Equivalent d') {c : τ → Index n → ℂ} :
    d'.HasCoordinates c ↔ d.HasCoordinates c := by
  obtain ⟨a, -, ha⟩ := h
  have e : ∀ t ξ (p : Index n), cosetDet (d'.coset t ξ) p.1 = cosetDet (d.coset t ξ) p.1 :=
    fun t ξ p => by rw [funext (ha t ξ), cosetDet_smul _ p.2.1]
  simp only [DecoratedRepresentation.hasCoordinates_iff, e]

lemma Equivalent.isGeneric_iff (h : d.Equivalent d') : d'.IsGeneric ↔ d.IsGeneric := by
  obtain ⟨a, -, ha⟩ := h
  simp only [DecoratedRepresentation.isGeneric_iff]
  refine forall₂_congr fun t ξ => forall₂_congr fun p hp => ?_
  rw [funext (ha t ξ), cosetDet_smul _ hp]

end Ptolemy.DecoratedRepresentation

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ) {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M]
  (h : g.space ≃ₜ BoundaryCollapse M)
  (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) {n : ℕ} {y₀ : M}

omit [CompactSpace M] [T2Space M] in
lemma pathConnectedSpace_of_connectedSpace [ConnectedSpace M] : PathConnectedSpace M :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  pathConnectedSpace_iff_connectedSpace.2 ‹_›

/-- Every point of the Ptolemy variety is the coordinates of a generic decorated
boundary-unipotent representation. -/
theorem exists_isUnipotentOn_hasCoordinates (hord : g.IsOrdered) {c : τ → Index n → ℂ}
    (hc : c ∈ variety g n) :
    ∃ d : DecoratedRepresentation g (g.complementMap h hcone) y₀ n,
      d.IsGeneric ∧ FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) d.rep ∧
        d.HasCoordinates c := by
  have : CompactSpace g.space := h.symm.compactSpace
  have := g.finite_of_compactSpace
  obtain ⟨T, F, d, hT, hrep, hgen, hco⟩ := exists_decoration (y₀ := y₀) hord
    (fun F => g.exists_transport_complementMap_eq h hcone
      ⟨F.primitives.hol, F.primitives.hol_trans, F.primitives.hol_eq_of_homotopic⟩) hc
  obtain ⟨push, hpush, ⟨Φ⟩⟩ := exists_pushToCorners g h hcone
  exact ⟨d, hgen, hrep ▸ isUnipotentOn_decorationRep T F push hpush Φ hT, hco⟩

/-- Two decorated representations with the same coordinates in the variety are equivalent. -/
theorem equivalent_of_hasCoordinates [ConnectedSpace M] (hord : g.IsOrdered)
    {c : τ → Index n → ℂ} (hc : c ∈ variety g n)
    {d d' : DecoratedRepresentation g (g.complementMap h hcone) y₀ n}
    (hd : d.HasCoordinates c) (hd' : d'.HasCoordinates c) : d.Equivalent d' := by
  have : CompactSpace g.space := h.symm.compactSpace
  have := g.finite_of_compactSpace
  have := pathConnectedSpace_of_connectedSpace (M := M)
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ y₀))
  have : Nonempty τ := ⟨t⟩
  exact DecoratedRepresentation.equivalent_of_hasCoordinates hord (exists_nhds_loop_null (n := 3))
    (g.exists_map_complementMap_eq h hcone) hc hd hd'

end TetrahedralGluing

end
