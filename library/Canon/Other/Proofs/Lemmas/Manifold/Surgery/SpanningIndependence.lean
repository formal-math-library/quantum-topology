import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurned
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CyclesOffSubset

/-!
# Independence of the spanning chain in the complement of a link

Two-cycles of the complement of a link are homologous there to cycles in arbitrarily thin collars,
on which the fixed collar field has degree zero as the radial field is independent of it. So a
field equal to the fixed one in a thin collar has the same invariant on all spanning chains with
the same boundary.

## Main results

* `Canon.FieldDegree.fieldInvariant_eq_of_boundary_eq_add`
* `Canon.Link.IsOpenTubeFamily.exists_homologous_thinCollar`
* `Canon.Link.IsOpenTubeFamily.fieldInvariant_eq_of_collarField`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

namespace FieldDegree

variable {E A K : Set (EuclideanSpace ℝ (Fin 3))} {g : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {S S' cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2} {P : Finset (EuclideanSpace ℝ (Fin 3))}
  {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}

/-- Spanning chains with the same boundary whose difference is homologous in the domain to a cycle
of degree zero in the collar give the same invariant. -/
theorem fieldInvariant_eq_of_boundary_eq_add (hg : IsSingularField E g P)
    (hS : S ∈ chainsWithin A 2) (hS' : S' ∈ chainsWithin A 2) (hA : A ⊆ E \ ↑P)
    (hK : K ⊆ E \ ↑P) (hbd : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 S)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush g 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : c ∈ chainsWithin E 3)
        {t : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (ht : t ∈ chainsWithin K 2) (hSS' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = S - S' -
        t)
    (ht0 : fieldDegree g t = 0) (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈
        chainsWithin K 1)
    (hη : η ∈ chainsOf (IsSweepEdge A K))
    (hη' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ p ∈ P, fieldIndex g p • pointChain
        p) :
    fieldInvariant g S cb η = fieldInvariant g S' cb η := by
  have htc : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 t = 0 := by
    have h := congrArg (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1) hSS'
    rw [singularBoundary_boundary, map_sub, map_sub, hbd, sub_self, zero_sub, eq_comm,
      neg_eq_zero] at h
    exact h
  have hAK : A ∪ K ⊆ E \ ↑P := union_subset hA hK
  have hS₁ : S ∈ chainsWithin (A ∪ K) 2 := chainsWithin_mono subset_union_left hS
  have hS₂ : S' ∈ chainsWithin (A ∪ K) 2 := chainsWithin_mono subset_union_left hS'
  have ht' : t ∈ chainsWithin (A ∪ K) 2 := chainsWithin_mono subset_union_right ht
  have hη₂ : η ∈ chainsOf (IsSweepEdge (A ∪ K) K) :=
    chainsOf_le (fun e he => toChain_mem_chainsOf ⟨fun h => h.elim he.1 (he.2.2 _),
      fun h => h.elim he.2.1 (he.2.2 _), he.2.2⟩) hη
  rw [fieldInvariant_eq_of_boundary_eq hg hS₁ (add_mem hS₂ ht') hAK hcb hb hc
    (by rw [hSS']; abel) hSK hη₂ hη']
  have hgc : ContinuousOn g (A ∪ K) := hg.continuousOn.mono fun x hx => (hAK hx).1
  have hne : MapsTo g (A ∪ K) {0}ᶜ := fun x hx => hg.ne_zero x (hAK hx).1 (hAK hx).2
  obtain ⟨hm, hm0⟩ := fieldPush_sub_mem hgc hne hS₂ hcb (hbd ▸ hb)
  simp only [fieldInvariant]
  rw [map_add, add_sub_right_comm,
    sphereDegree_add hm hm0 (fieldPush_mem hgc hne ht')
      (by rw [singularBoundary_fieldPush hgc ht', htc, map_zero]),
    show sphereDegree (fieldPush g 2 t) = 0 from ht0,
    sweepDegree_add_left hS₂ (hbd ▸ hSK) ht' (singularBoundary_mem_chainsWithin ht) hη₂,
    sweepDegree_eq_zero_of_avoid ht hη₂, add_zero, add_zero]

end FieldDegree

namespace Link.IsOpenTubeFamily

open FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    (hτ : L.IsOpenTubeFamily τ)
include hτ

/-- A cycle of the complement is homologous there to one in a thin collar. -/
theorem exists_homologous_thinCollar {r : ℝ} (hr : 0 < r)
    {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin L.complement 2) (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z =
        0) :
    ∃ t ∈ chainsWithin (thinCollar τ r) 2, ∃ w ∈ chainsWithin L.complement 3,
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 w = z - t := by
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, τ j '' {p | ‖p.2‖ < r}
  have hQ : IsOpen Q := isOpen_iUnion fun j => isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hτ.map_nhds_eq j p]
    exact image_mem_map ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp))
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle hz0
  have hu : L.complement ∪ Q = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ L.image
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨j, (t, 0), by simpa using hr, hτ.core j t⟩)
    · exact Or.inl hx
  obtain ⟨t, ht, w, hw, hwe⟩ := exists_inter_homologous L.isCompact_image.isClosed.isOpen_compl hQ
    hz (hu ▸ chainsWithin_univ (X := (EuclideanSpace ℝ (Fin 3))) (n := 3) ▸ AddSubgroup.mem_top c)
        hc
  refine ⟨t, chainsWithin_mono (fun x hx => ?_) ht, w, hw, hwe⟩
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx.2
  refine ⟨j, p, fun h0 => hx.1 (mem_iUnion.2 ⟨j, p.1, ?_⟩), hp, rfl⟩
  rw [← hτ.core, show p = (p.1, 0) from Prod.ext rfl h0]

/-- A field equal to the fixed collar field in a thin collar has degree zero on its cycles. -/
theorem fieldDegree_eq_zero_of_collarField (hs : ∀ i, tubeSign (τ i) ≠ 0)
    {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    (hg : EqOn g (collarField τ) (thinCollar τ (1 / 4)))
        {t : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (ht : t ∈ chainsWithin (thinCollar τ (1 / 4)) 2)
        (ht0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 t = 0) :
    fieldDegree g t = 0 := by
  have hc : ContinuousOn (collarField τ) (thinCollar τ (1 / 4)) := by
    rintro _ ⟨i, p, -, -, rfl⟩
    refine (hτ.continuousAt_tubeExtend (fun i t z => by simp only [hτ.fderiv_add_one])
      (Continuous.continuousAt ?_)).continuousWithinAt
    exact (((hτ.smooth i).continuous_fderiv (by simp)).clm_apply
      (continuous_const.prodMk (continuous_const.mul continuous_snd))).const_smul (-tubeSign (τ i))
  obtain ⟨y, rfl⟩ := exists_pushChain_eq ht
  have hy0 : singularBoundary _ 1 y = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, ht0, map_zero])
  rw [fieldDegree, fieldPush_congr hg ht, fieldPush_eq_pushChain hc]
  let fb : C(thinCollar τ (1 / 4), (EuclideanSpace ℝ (Fin 3))) := ⟨_, hc.domRestrict⟩
  let fR : C(thinCollar τ (1 / 4), (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun x => collarRadial τ x, hτ.continuous_collarRadial.comp continuous_subtype_val⟩
  have hind : ∀ x, LinearIndependent ℝ ![fb x, fR x] := fun x =>
    hτ.linearIndependent_collar hs (thinCollar_mono (by norm_num) x.2)
  have hy : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain fb 2 y) = 0 := by
    rw [← pushChain_singularBoundary, hy0, map_zero]
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_cycle hy
  rw [sphereDegree_eq (pushChain_mem fb (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))))
      (fun x => (hind x).ne_zero 0) y) hw,
    chainDegree, degreeAt_eq_zero_of_linearIndependent (m := 1) ⟨1, rfl⟩ fb fR hind hy0 hw,
    mul_zero]

/-- A singular field of the complement that is the fixed field in a thin collar has the same
invariant on all spanning chains off its zeros with the same boundary in the collar. -/
theorem fieldInvariant_eq_of_collarField (hs : ∀ i, tubeSign (τ i) ≠ 0)
    {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hg : IsSingularField L.complement g P) {r : ℝ}
        (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (hgb : EqOn g (collarField τ) (thinCollar τ (1 / 4)))
    (hP : Disjoint (thinCollar τ r) ↑P) {A : Set (EuclideanSpace ℝ (Fin 3))}
        (hA : A ⊆ L.complement \ ↑P)
    {S S' cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin A 2)
        (hS' : S' ∈ chainsWithin A 2)
    (hbd : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S' = singularBoundary
        (EuclideanSpace ℝ (Fin 3)) 1 S)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ r) 1)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush g 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
        (hη : η ∈ chainsOf (IsSweepEdge A (thinCollar τ r)))
    (hη' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ p ∈ P, fieldIndex g p • pointChain
        p) :
    fieldInvariant g S cb η = fieldInvariant g S' cb η := by
  have h0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S - S') = 0 := by
    rw [map_sub, hbd, sub_self]
  obtain ⟨t, ht, w, hw, hwe⟩ := hτ.exists_homologous_thinCollar hr
    (chainsWithin_mono (hA.trans sdiff_subset) (sub_mem hS hS')) h0
  have ht0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 t = 0 := by
    have h := congrArg (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1) hwe
    rwa [singularBoundary_boundary, map_sub, h0, zero_sub, eq_comm, neg_eq_zero] at h
  exact fieldInvariant_eq_of_boundary_eq_add hg hS hS' hA
    (fun x hx => ⟨hτ.thinCollar_subset_complement hx, hP.notMem_of_mem_left hx⟩) hbd hcb hb hw ht
    hwe (hτ.fieldDegree_eq_zero_of_collarField hs hgb
      (chainsWithin_mono (thinCollar_mono hr4) ht) ht0) hSK hη hη'

end Link.IsOpenTubeFamily

end Canon

end
