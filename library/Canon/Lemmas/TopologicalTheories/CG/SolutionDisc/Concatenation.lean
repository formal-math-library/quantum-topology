/-
A flat surface in a bounded manifold continued by a locally flat surface in `S³ × I`.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.FlatCharts
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SeamChart
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Manifold3.ClopenPiece

/-!
# Continuing a flat surface through a collar of the sphere

Let the sphere be the boundary of a compact 4-manifold `Q` and let `D` be a proper flat surface
of `Q` which, near the boundary, is a product in a collar of a tube of its boundary circles.
Glued to a locally flat surface of `S³ × [0, 1]` with the same trace at `0` it is a proper flat
surface of `Q ∪ S³ × [0, 1]`.

Route: at the seam the collar of the first surface and a chart of the second glue along the face
(`FarTopology.CG.hasFlatChartAt_seam`).

## Main results

* `FarTopology.CG.isTopologicalManifold_collarExtension`: the glued manifold and its boundary.
* `FarTopology.CG.isProperSubmanifold_concatenation`: the glued surface is flat.
-/

open Set Metric Topology Function TopManifold
open scoped Manifold unitInterval NNReal

noncomputable section

namespace FarTopology.CG

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The bottom of the cylinder over the sphere. -/
def cylinderBottom : C(S3, S3 × I) := ⟨fun x => (x, 0), by fun_prop⟩

/-- The top of the cylinder over the sphere. -/
def cylinderTop : C(S3, S3 × I) := ⟨fun x => (x, 1), by fun_prop⟩

/-- Every point of the three-sphere lies in a chart into `ℝ³`. -/
theorem exists_chart_threeSphere (x : S3) :
    ∃ φ : OpenPartialHomeomorph S3 (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩

/-- The cylinder over the sphere is a 4-manifold bounded by its two ends. -/
theorem isTopologicalManifold_cylinder :
    IsTopologicalManifold 4 (S3 × I) ∧
      range cylinderBottom ∪ range cylinderTop = boundary 4 (S3 × I) := by
  refine ⟨isTopologicalManifold_of_compactSpace fun x => exists_halfSpaceChart_prod' (k := 1)
    (m := 3) (exists_chart_threeSphere x.1) (exists_halfSpaceChart_unitInterval x.2), ?_⟩
  ext ⟨x, t⟩
  refine Iff.trans ?_ (mem_boundary_prod_iff' (k := 1) (m := 3) (exists_chart_threeSphere x)
    (exists_halfSpaceChart_unitInterval t)).symm
  rw [boundary_unitInterval]
  constructor
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact Or.inl (Prod.ext_iff.1 hy).2.symm
    · exact Or.inr (Prod.ext_iff.1 hy).2.symm
  · rintro (rfl | rfl)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

/-- The bottom end of the cylinder is an embedding. -/
theorem isEmbedding_cylinderBottom : IsEmbedding cylinderBottom :=
  isEmbedding_prodMkLeft 0

/-- The top end of the cylinder is an embedding. -/
theorem isEmbedding_cylinderTop : IsEmbedding cylinderTop :=
  isEmbedding_prodMkLeft 1

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {e : C(S3, Q)}

/-- The manifold with the cylinder glued on, and its boundary. -/
theorem isTopologicalManifold_collarExtension (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) :
    IsTopologicalManifold 4 (GluedSpace e cylinderBottom) ∧
      boundary 4 (GluedSpace e cylinderBottom) =
        range (GluedSpace.inr e cylinderBottom ∘ cylinderTop) := by
  have hd : Disjoint (range cylinderBottom) (range cylinderTop) := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact zero_ne_one (α := I) (Prod.ext_iff.1 hy).2.symm
  exact ⟨isTopologicalManifold_gluedSpace hQ he heb isTopologicalManifold_cylinder.1
      isEmbedding_cylinderBottom hd isTopologicalManifold_cylinder.2,
    boundary_gluedSpace hQ he heb isTopologicalManifold_cylinder.1
      isEmbedding_cylinderBottom hd isTopologicalManifold_cylinder.2⟩

omit [CompactSpace Q] in
/-- **Flat continuation.** -/
theorem isProperSubmanifold_concatenation (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    {D : Set Q} (hD : IsClosed D) (hDint : ∀ x ∈ D, x ∉ range e → HasFlatChartAt 4 2 D x)
    {τ : Circle × ℂ → S3} (hτ : IsOpenEmbedding τ) {Ψ : ℝ≥0 × (Circle × ℂ) → Q}
    (hΨ : IsOpenEmbedding Ψ) (hΨ0 : ∀ q, Ψ (0, q) = e (τ q))
    (hΨb : ∀ p, Ψ p ∈ range e → p.1 = 0) (hΨD : ∀ p, Ψ p ∈ D ↔ p.2.2 = 0)
    {S : Type*} [TopologicalSpace S] [CompactSpace S] {c : S → S3 × I}
    (hc : IsLocallyFlatEmbedding {x : S3 × I | x.2 = 0 ∨ x.2 = 1} c)
    (hDb : ∀ x, e x ∈ D ↔ cylinderBottom x ∈ range c)
    (hcτ : ∀ x, cylinderBottom x ∈ range c → x ∈ range τ) :
    IsProperSubmanifold 4 2
      (GluedSpace.inl e cylinderBottom '' D ∪ GluedSpace.inr e cylinderBottom '' range c) := by
  classical
  have := hQ.t2Space
  have hec : IsClosedEmbedding e := e.continuous.isClosedEmbedding he.injective
  have hbc : IsClosedEmbedding cylinderBottom :=
    cylinderBottom.continuous.isClosedEmbedding isEmbedding_cylinderBottom.injective
  set l := GluedSpace.inl e cylinderBottom
  set r := GluedSpace.inr e cylinderBottom
  have hl : IsClosedEmbedding l := GluedSpace.isClosedEmbedding_inl hec hbc
  have hr : IsClosedEmbedding r := GluedSpace.isClosedEmbedding_inr hec hbc
  have hlr : ∀ {x z}, l x = r z ↔ ∃ y, e y = x ∧ cylinderBottom y = z := fun {x z} =>
    (GluedSpace.inl_eq_inr_iff hec.injective hbc.injective).trans
      (exists_congr fun _ => and_congr eq_comm eq_comm)
  set E := l '' D ∪ r '' range c with hE
  have hlE : ∀ x, l x ∈ E ↔ x ∈ D := fun x => by
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨z, hz, h⟩)
    · exact hl.injective h ▸ hy
    · obtain ⟨y, rfl, rfl⟩ := hlr.1 h.symm
      exact (hDb y).2 hz
  have hrE : ∀ z, r z ∈ E ↔ z ∈ range c := fun z => by
    refine ⟨?_, fun h => Or.inr ⟨z, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨w, hw, h⟩)
    · obtain ⟨x, rfl, rfl⟩ := hlr.1 h
      exact (hDb x).1 hy
    · exact hr.injective h ▸ hw
  refine ⟨by norm_num, (hl.isClosedMap _ hD).union
    (hr.isClosedMap _ (isCompact_range hc.1.continuous).isClosed), ?_⟩
  -- off the seam
  have hleft : ∀ x ∈ D, x ∉ range e → HasFlatChartAt 4 2 E (l x) := fun x hx hxe => by
    have hf := GluedSpace.isOpenEmbedding_inl_compl hec hbc
    refine HasFlatChartAt.of_isOpenEmbedding hf (x := ⟨x, hxe⟩) ?_
    refine HasFlatChartAt.of_image_of_isOpenEmbedding
      hec.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal ?_
    refine (hDint x hx hxe).of_inter_eq hec.isClosed_range.isOpen_compl hxe ?_
    ext y
    constructor
    · exact fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hy'⟩, (hlE y).2 hy, rfl⟩, hy'⟩
    · rintro ⟨⟨u, hu, rfl⟩, hy'⟩
      exact ⟨(hlE u.1).1 hu, hy'⟩
  have hright : ∀ z ∈ range c, z ∉ range cylinderBottom →
      HasFlatChartAt 4 2 E (r z) ∨ HasBoundaryChartAt 4 2 E (r z) := fun z hz hzb => by
    have hf := GluedSpace.isOpenEmbedding_inr_compl hec hbc
    have hv := hbc.isClosed_range.isOpen_compl
    have hset : range c ∩ (range cylinderBottom)ᶜ =
        Subtype.val '' ((range cylinderBottom)ᶜ.domRestrict r ⁻¹' E) ∩
          (range cylinderBottom)ᶜ := by
      ext y
      constructor
      · exact fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hy'⟩, (hrE y).2 hy, rfl⟩, hy'⟩
      · rintro ⟨⟨u, hu, rfl⟩, hy'⟩
        exact ⟨(hrE u.1).1 hu, hy'⟩
    by_cases hz1 : z.2 = 1
    · obtain ⟨Φ, hzΦ, -, hΦD, hΦB⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc hz
        (Or.inr hz1) isOpen_univ (mem_univ z)
      exact Or.inr (HasBoundaryChartAt.of_isOpenEmbedding hf (x := ⟨z, hzb⟩)
        (HasBoundaryChartAt.of_image_of_isOpenEmbedding hv.isOpenEmbedding_subtypeVal
          ((hasBoundaryChartAt_of_splitChart Φ hzΦ ((hΦB z hzΦ).1 (Or.inr hz1)) hΦD).of_inter_eq
            hv hzb hset)))
    · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding hf (x := ⟨z, hzb⟩)
        (HasFlatChartAt.of_image_of_isOpenEmbedding hv.isOpenEmbedding_subtypeVal
          ((hasFlatChartAt_of_isLocallyFlatEmbedding hc hz fun h => h.elim
            (fun h0 => hzb ⟨z.1, Prod.ext rfl h0.symm⟩) hz1).of_inter_eq hv hzb hset)))
  -- at the seam
  have hseam : ∀ y, cylinderBottom y ∈ range c → HasFlatChartAt 4 2 E (r (cylinderBottom y)) := by
    intro y hy
    have hlow : IsOpen {x : S3 × I | (x.2 : ℝ) < 1} :=
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
    obtain ⟨Φ, hyΦ, hΦlow, hΦD, hΦB⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc hy
      (Or.inl rfl) hlow (show ((0 : I) : ℝ) < 1 by simp)
    have hface : ∀ x ∈ Φ.source, (Φ x).1 = 0 ↔ x.2 = 0 := fun x hx => by
      rw [← hΦB x hx]
      exact ⟨fun h => h.resolve_right fun h1 => (show (x.2 : ℝ) < 1 from hΦlow hx).ne
        (congrArg Subtype.val h1), Or.inl⟩
    have hcov : range l ∪ range r = univ := eq_univ_of_forall fun x =>
      (GluedSpace.exists_inl_or_inr x).imp (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩)
        fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
    obtain ⟨q₀, hq₀⟩ := hcτ y hy
    have hrange : IsOpen (range τ) := hτ.isOpen_range
    -- the chart inside the tube
    have hΦ' : IsOpen (Prod.fst ⁻¹' range τ : Set (S3 × I)) := hrange.preimage continuous_fst
    have hy' : cylinderBottom y ∈ (Φ.restrOpen _ hΦ').source := ⟨hyΦ, ⟨q₀, hq₀⟩⟩
    have hg : IsEmbedding (cylinderBottom ∘ τ) :=
      isEmbedding_cylinderBottom.comp hτ.isEmbedding
    rw [← hq₀]
    refine hasFlatChartAt_seam hl hr hcov hΨ hg
      (fun q => by rw [hΨ0]; exact GluedSpace.inl_seam _) ?_ (Φ.restrOpen _ hΦ') ?_ ?_
      (fun b hb => (hrE b).trans (hΦD b hb.1))
      (show cylinderBottom (τ q₀) ∈ _ by rw [hq₀]; exact hy')
    · rintro p ⟨z, hz⟩
      obtain ⟨x, hx, -⟩ := hlr.1 hz.symm
      exact hΨb p ⟨x, hx⟩
    · rintro b ⟨hb, q, hq⟩
      refine (hface b hb).trans ⟨fun h0 => ⟨q, Prod.ext hq h0.symm⟩, ?_⟩
      rintro ⟨q', rfl⟩
      rfl
    · intro p
      rw [hlE, hΨD, show r ((cylinderBottom ∘ τ) p.2) = l (Ψ (0, p.2)) by
        rw [hΨ0]; exact (GluedSpace.inl_seam _).symm, hlE, hΨD]
  rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
  · by_cases hxe : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxe
      refine Or.inl ?_
      rw [show l (e y) = r (cylinderBottom y) from GluedSpace.inl_seam y]
      exact hseam y ((hDb y).1 hx)
    · exact Or.inl (hleft x hx hxe)
  · by_cases hzb : z ∈ range cylinderBottom
    · obtain ⟨y, rfl⟩ := hzb
      exact Or.inl (hseam y hz)
    · exact hright z hz hzb

end FarTopology.CG
