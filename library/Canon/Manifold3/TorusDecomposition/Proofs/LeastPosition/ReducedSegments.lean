/-
Annular segments between the bands are essential annuli of their pieces.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Collar
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Segments as essential annuli

Let one of two crossing sets be thickened along its band and keep, near its middle, on either
side of a band of the other.  A component of it off that band which is an annulus with its rims in
the ends of the band then has a product neighbourhood in its piece.  If its core is injective on
fundamental groups and its spanning arc is not homotopic into the ends, it is an essential annulus
of the piece.

## Main results

* `NormalSurfaces.TorusUniqueness.isReduced_of_segments`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The frontier of what an open band leaves is in the ends of the band. -/
theorem frontier_cutSet_subset {S : Set M} (hS : IsCompact S) {c : ↥S × ℝ → M}
    (hc : IsOpenEmbedding c) : frontier (cutSet c) ⊆ c '' {p | p.2 = 1 ∨ p.2 = -1} := by
  intro z hz
  have ho : IsOpen (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) :=
    hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  rw [frontier_compl, ho.frontier_eq] at hz
  obtain ⟨p, hp, rfl⟩ := (isClosed_band hS hc).closure_subset_iff.2
    (image_mono fun p hp => Ioo_subset_Icc_self hp) hz.1
  refine ⟨p, ?_, rfl⟩
  by_contra hp'
  have hp' : p.2 ≠ 1 ∧ p.2 ≠ -1 := not_or.1 hp'
  exact hz.2 ⟨p, ⟨hp.1.lt_of_ne hp'.2.symm, hp.2.lt_of_ne hp'.1⟩, rfl⟩

omit [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- An annulus component off the band has a product neighbourhood along the band of the second
set. -/
private theorem exists_annulusCollar {S B : Set M}
    (X : Canon.Crossing S B (Canon.manifoldInterior 3 M))
    (hBO : B ⊆ Canon.manifoldInterior 3 M) {c : ↥S × ℝ → M}
    (hband : ∃ ε > 0, ∀ (y : (B ∩ Canon.manifoldInterior 3 M : Set M)) (b : Ioo (-1 : ℝ) 1),
      |(b : ℝ)| < ε → (X.right (y, b) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔
        (y : M) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}))
    (hloc : ∀ y ∈ B ∩ cutSet c, ∃ V, IsOpen V ∧ y ∈ V ∧
      V ∩ (B ∩ cutSet c) ⊆ connectedComponentIn (B ∩ cutSet c) y)
    {x : M} {a : C(Circle × I, M)} (hai : Injective a)
    (har : range a = connectedComponentIn (B ∩ cutSet c) x)
    (haK : ∀ p, a p ∈ connectedComponentIn (B ∩ cutSet c) x)
    (haP : ∀ p, a p ∈ connectedComponentIn (cutSet c) x) :
    ∃ G : (Circle × I) × ℝ → ↥(connectedComponentIn (cutSet c) x), IsOpenEmbedding G ∧
      ∀ p, G (p, 0) = ⟨a p, haP p⟩ := by
  set K := connectedComponentIn (B ∩ cutSet c) x with hK
  set P := connectedComponentIn (cutSet c) x
  obtain ⟨ε, hε, hband⟩ := hband
  have hKY : ∀ {y}, y ∈ connectedComponentIn (B ∩ cutSet c) x → y ∈ B ∩ cutSet c := fun hy =>
    connectedComponentIn_subset _ _ hy
  let η := min ε 1
  have hη : 0 < η := lt_min hε one_pos
  let sq : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let w : ℝ → Ioo (-1 : ℝ) 1 := fun t =>
    Canon.shrinkIoo hη (min_le_right _ _) (sq (t + sq.symm ⟨0, by norm_num⟩))
  have hwo : IsOpenEmbedding w := (Canon.isOpenEmbedding_shrinkIoo hη _).comp
    (sq.toHomeomorph.isOpenEmbedding.comp
      (Homeomorph.addRight (sq.symm ⟨0, by norm_num⟩)).isOpenEmbedding)
  have hwε : ∀ t, |(w t : ℝ)| < ε := fun t => by
    rw [Canon.coe_shrinkIoo, abs_mul, abs_of_pos hη]
    calc η * _ < η * 1 := mul_lt_mul_of_pos_left (abs_lt.2 (sq _).2) hη
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
  have hw0 : w 0 = ⟨0, by norm_num⟩ := by
    refine Subtype.ext ?_
    rw [Canon.coe_shrinkIoo, zero_add, sq.apply_symm_apply]
    exact mul_zero η
  let F : (B ∩ Canon.manifoldInterior 3 M : Set M) × ℝ → M := fun q => X.right (q.1, w q.2)
  have hFY : ∀ q, F q ∈ cutSet c ↔ (q.1 : M) ∈ cutSet c := fun q =>
    not_congr (hband q.1 (w q.2) (hwε q.2))
  let e : (Circle × I) × ℝ → ↥(F ⁻¹' cutSet c) := fun q =>
    ⟨(⟨a q.1, (hKY (haK q.1)).1, hBO (hKY (haK q.1)).1⟩, q.2),
      (hFY _).2 (hKY (haK q.1)).2⟩
  have he : IsOpenEmbedding e := by
    refine ⟨.of_comp ?_ continuous_subtype_val ?_, ?_⟩
    · exact (((a.continuous.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _
    · let j : Circle × I → (B ∩ Canon.manifoldInterior 3 M : Set M) :=
        fun p => ⟨a p, (hKY (haK p)).1, hBO (hKY (haK p)).1⟩
      have hjc : Continuous j := a.continuous.subtype_mk _
      exact (hjc.isClosedEmbedding fun p q h => hai (congrArg Subtype.val h)).isEmbedding.prodMap
        IsEmbedding.id
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨q, rfl⟩
      obtain ⟨V, hV, hyV, hVK⟩ := hloc (a q.1) (hKY (haK q.1))
      refine Filter.mem_of_superset ((hV.preimage (by fun_prop :
        Continuous fun r : ↥(F ⁻¹' cutSet c) => (r.1.1 : M))).mem_nhds hyV) fun r hr => ?_
      have hrK : (r.1.1 : M) ∈ K := by
        rw [hK, connectedComponentIn_eq (haK q.1)]
        exact hVK ⟨hr, r.1.1.2.1, (hFY r.1).1 r.2⟩
      obtain ⟨p, hp⟩ := har.superset hrK
      exact ⟨(p, r.1.2), Subtype.ext (Prod.ext (Subtype.ext hp) rfl)⟩
  let G : (Circle × I) × ℝ → ↥(cutSet c) := fun q => (cutSet c).restrictPreimage F (e q)
  have hG : IsOpenEmbedding G := ((X.isOpenEmbedding_right.comp
    (IsOpenEmbedding.id.prodMap hwo)).restrictPreimage (cutSet c)).comp he
  have hG0 : ∀ p, (G (p, 0) : M) = a p := fun p => by
    show X.right (_, w 0) = a p
    rw [hw0]
    exact X.right_zero _
  let : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hGP : ∀ q, (G q : M) ∈ P := fun q => by
    rw [show P = connectedComponentIn (cutSet c) (a (1, 0)) from
      connectedComponentIn_eq (haP _)]
    refine (isPreconnected_range (f := fun q => (G q : M))
      (continuous_subtype_val.comp hG.continuous)).subset_connectedComponentIn
      ⟨((1, 0), 0), hG0 _⟩ ?_ (mem_range_self q)
    rintro _ ⟨q', rfl⟩
    exact (G q').2
  let G' : (Circle × I) × ℝ → P := fun q => ⟨G q, hGP q⟩
  have hG'c : Continuous G' := (continuous_subtype_val.comp hG.continuous).subtype_mk hGP
  have hG'v : Subtype.val ∘ G' = Subtype.val ∘ G := rfl
  refine ⟨G', ⟨.of_comp hG'c continuous_subtype_val ?_, ?_⟩, fun p => Subtype.ext (hG0 p)⟩
  · rw [hG'v]
    exact IsEmbedding.subtypeVal.comp hG.isEmbedding
  convert hG.isOpen_range.preimage
    (continuous_inclusion (connectedComponentIn_subset (cutSet c) x)) using 1
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, Subtype.ext (congrArg Subtype.val hq :)⟩

/-- **Segments are essential annuli**: the segments of the second of two crossing sets off a band
about the first that meet the ends are essential annuli of their pieces, if they are annuli with
injective cores and with no spanning arc homotopic into the ends. -/
theorem isReduced_of_segments {S B : Set M}
    (X : Canon.Crossing S B (Canon.manifoldInterior 3 M)) (hS : IsCompact S)
    (hBO : B ⊆ Canon.manifoldInterior 3 M)
    {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c)
    (hcr : range c ⊆ Canon.manifoldInterior 3 M)
    (hband : ∃ ε > 0, ∀ (y : (B ∩ Canon.manifoldInterior 3 M : Set M)) (b : Ioo (-1 : ℝ) 1),
      |(b : ℝ)| < ε → (X.right (y, b) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔
        (y : M) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}))
    (hloc : ∀ y ∈ B ∩ cutSet c, ∃ V, IsOpen V ∧ y ∈ V ∧
      V ∩ (B ∩ cutSet c) ⊆ connectedComponentIn (B ∩ cutSet c) y)
    (hann : ∀ x ∈ B ∩ cutSet c,
      (connectedComponentIn (B ∩ cutSet c) x ∩ c '' {p | p.2 = 1 ∨ p.2 = -1}).Nonempty →
      ∃ a : C(Circle × I, M), Injective a ∧
        range a = connectedComponentIn (B ∩ cutSet c) x ∧
        (∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) ∧
        ∀ z, Injective (FundamentalGroup.map
          (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z))
    (harc : ∀ x ∈ B ∩ cutSet c, ∀ a : C(Circle × I, M), Injective a →
      range a = connectedComponentIn (B ∩ cutSet c) x →
      (∀ p, a p ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) →
      ∀ η : Path (a (1, 0)) (a (1, 1)), (∀ t, η t ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}) →
        ¬ η.Homotopic
          { toFun := fun t => a (1, t)
            continuous_toFun := a.continuous.comp (continuous_const.prodMk continuous_id)
            source' := rfl
            target' := rfl }) :
    IsReduced B (cutSet c) := by
  intro x hx hfr hdis
  obtain ⟨a, hai, har, hae, hcore⟩ :=
    hann x hx (hfr.mono (inter_subset_inter_right _ (frontier_cutSet_subset hS hc)))
  set K := connectedComponentIn (B ∩ cutSet c) x with hK
  set P := connectedComponentIn (cutSet c) x
  have haK : ∀ p, a p ∈ K := fun p => har ▸ mem_range_self p
  have hKY : ∀ {y}, y ∈ K → y ∈ B ∩ cutSet c := fun hy => connectedComponentIn_subset _ _ hy
  have hKP : K ⊆ P := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) fun y hy => (hKY hy).2
  let a' : C(Circle × I, P) := ⟨fun p => ⟨a p, hKP (haK p)⟩, a.continuous.subtype_mk _⟩
  have hbd : Canon.manifoldBoundary 3 P =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hS hc hx.2
  have hbM : ∀ p, a p ∉ (𝓡∂ 3).boundary M := fun p hp => disjoint_left.1 hdis (haK p)
    (Canon.manifoldBoundary_eq_boundary.superset hp)
  refine ⟨a', ⟨?_, fun p => ?_, fun z => ?_, fun η hη => ?_⟩, ?_⟩
  · exact exists_annulusCollar X hBO hband hloc hai har haK fun p => hKP (haK p)
  · rw [hbd, mem_preimage, mem_union, or_iff_left (show (a' p : M) ∉ _ from hbM p)]
    exact hae p
  · exact Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M))) (hcore z)
  · -- a path of the boundary from an end stays in the ends
    refine fun hh => harc x hx a hai har hae (η.map continuous_subtype_val) (fun t => ?_)
      (hh.map ⟨_, continuous_subtype_val⟩)
    have hcov : range (fun t => (η t : M)) ⊆
        c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M :=
      range_subset_iff.2 fun t => hbd.subset (hη t)
    by_contra ht
    obtain ⟨y, -, ⟨p, -, rfl⟩, hy⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (f := fun t => (η t : M))
        (continuous_subtype_val.comp η.continuous)) _ _ (isClosed_ends hS hc)
      (Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸ Canon.isClosed_manifoldBoundary) hcov
      ⟨_, mem_range_self 0, by
        show (η 0 : M) ∈ _
        rw [η.source]
        exact (hae _).2 (.inl rfl)⟩
      ⟨_, mem_range_self t, (hcov (mem_range_self t)).resolve_left ht⟩
    exact (Canon.manifoldBoundary_eq_boundary.superset hy) (hcr (mem_range_self p))
  · exact har

end NormalSurfaces.TorusUniqueness

end
