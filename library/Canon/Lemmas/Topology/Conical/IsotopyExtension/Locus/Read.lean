/-
Families read in one chart.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.PartialFamily
import Canon.Lemmas.Topology.Conical.Radial

/-!
# Families read in one chart

A family of maps of a space is read in one chart as a map of its basic, with the parameters in
front of the cone-locus.  On parts which stay in the chart, the family is conically smooth when
this map is, and a pair of inverse conically smooth maps of open parts of the basic over the
parameters gives a partial family.

## Main definitions

* `Topology.BasicChart.read φ f`: the family `f` in the chart `φ`.
* `Topology.PartialFamily.ofChart`: the partial family of a pair of maps of the basic.

## Main results

* `Topology.IsConicallySmoothFamilyOn.smoothOn_read`, `Topology.isConicallySmoothFamilyOn_of_read`.
-/

open Set Filter

noncomputable section

namespace Topology

variable {Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- A family read in a chart. -/
def BasicChart.read (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace)
    (f : E × Y.carrier → Y.carrier) :
    (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  Function.invFun φ.map ∘ f ∘ φ.prodMap E

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem BasicChart.map_read {f : E × Y.carrier → Y.carrier}
    {x : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier}
    (hx : f (φ.prodMap E x) ∈ range φ.map) : φ.map (φ.read f x) = f (φ.prodMap E x) :=
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  Function.invFun_eq hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem BasicChart.read_eq (hφ : φ ∈ Y.charts) {f : E × Y.carrier → Y.carrier}
    {x : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier}
    {y : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    (hx : f (φ.prodMap E x) = φ.map y) : φ.read f x = y :=
  (Y.str.isOpenEmbedding_map hφ).injective ((BasicChart.map_read ⟨y, hx.symm⟩).trans hx)

/-- A conically smooth family is conically smooth in every chart. -/
theorem IsConicallySmoothFamilyOn.smoothOn_read {S : Set (E × Y.carrier)}
    {f : E × Y.carrier → Y.carrier} (hf : IsConicallySmoothFamilyOn E S f) (hφ : φ ∈ Y.charts) :
    conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) (φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range φ.map)) (φ.read f) :=
  hf φ hφ φ hφ _ fun _ hx => BasicChart.map_read hx.2

/-- A family which stays in a chart and is conically smooth there is conically smooth. -/
theorem isConicallySmoothFamilyOn_of_read (hφ : φ ∈ Y.charts) {S : Set (E × Y.carrier)}
    {f : E × Y.carrier → Y.carrier} (hS : S ⊆ univ ×ˢ range φ.map)
    (hfS : ∀ z ∈ S, f z ∈ range φ.map)
    (h : conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) (φ.prodMap E ⁻¹' S) (φ.read f)) :
    IsConicallySmoothFamilyOn E S f := by
  intro φ' hφ' ψ hψ g hg
  have := Y.str.compactSpace_link hφ'
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  set U := φ'.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map)
  have h₁ := ((smoothOn_transition Y.str hφ' hφ (Function.invFun φ.map ∘ φ'.map)
    (φ'.map ⁻¹' range φ.map) fun y hy => Function.invFun_eq hy).comp
      (Conical.smoothOn_base φ'.str (U := U)
        (u := fun p : E × EuclideanSpace ℝ (Fin φ'.dim) => p.2) isOpen_univ
        contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun z hz => (hS hz.1).2).pair
    (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin φ'.dim)))
  let l : (E × EuclideanSpace ℝ (Fin φ'.dim)) × OpenCone φ'.link.carrier →
      (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier := fun z =>
    ((z.1.1, (Function.invFun φ.map (φ'.map (z.1.2, z.2))).1),
      (Function.invFun φ.map (φ'.map (z.1.2, z.2))).2)
  have hl : ∀ z ∈ U, φ.prodMap E (l z) = φ'.prodMap E z := fun z hz =>
    Prod.ext rfl (Function.invFun_eq (hS hz.1).2)
  have h₂ := h.comp h₁ (fun z hz => by
    show φ.prodMap E (l z) ∈ S
    rw [hl z hz]
    exact hz.1)
  have hread : ∀ z ∈ U, φ.map (φ.read f (l z)) = f (φ'.prodMap E z) := fun z hz => by
    rw [BasicChart.map_read (by rw [hl z hz]; exact hfS _ hz.1), hl z hz]
  refine ((smoothOn_transition Y.str hφ hψ (Function.invFun ψ.map ∘ φ.map)
    (φ.map ⁻¹' range ψ.map) fun y hy => Function.invFun_eq hy).comp h₂ fun z hz => ?_).congr
      fun z hz => (Y.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  · show φ.map (φ.read f (l z)) ∈ range ψ.map
    rw [hread z hz]
    exact hz.2
  · show f (φ'.prodMap E z) = ψ.map (Function.invFun ψ.map (φ.map (φ.read f (l z))))
    rw [hread z hz]
    exact (Function.invFun_eq (hz.2 : f (φ'.prodMap E z) ∈ range ψ.map)).symm

omit [NormedSpace ℝ E] in
theorem isOpenEmbedding_prodMap (hφ : φ ∈ Y.charts) : IsOpenEmbedding (φ.prodMap E) :=
  ((IsOpenEmbedding.id (X := E)).prodMap (Y.str.isOpenEmbedding_map hφ)).comp
    (Homeomorph.prodAssoc E (EuclideanSpace ℝ (Fin φ.dim))
      (OpenCone φ.link.carrier)).isOpenEmbedding

section OfChart

variable {U V : Set ((E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)}
  {g h : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
    EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}

/-- The map of `E × Y` given by a map of the basic. -/
private def chartMapExt (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace)
    (g : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    E × Y.carrier → E × Y.carrier :=
  Function.extend (φ.prodMap E) (fun x => (x.1.1, φ.map (g x))) id

omit [NormedSpace ℝ E] in
private theorem chartMapExt_apply (hφ : φ ∈ Y.charts)
    (x : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :
    chartMapExt φ g (φ.prodMap E x) = (x.1.1, φ.map (g x)) :=
  (isOpenEmbedding_prodMap hφ).injective.extend_apply _ _ x

private theorem smooth_chartMapExt (hφ : φ ∈ Y.charts)
    (hg : conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U g) :
    IsConicallySmoothFamilyOn E (φ.prodMap E '' U) fun z => (chartMapExt φ g z).2 := by
  refine isConicallySmoothFamilyOn_of_read hφ ?_ ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨trivial, _, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨g x, by rw [chartMapExt_apply hφ]⟩
  · rw [(isOpenEmbedding_prodMap hφ).injective.preimage_image]
    exact hg.congr fun x _ => φ.read_eq hφ (by rw [chartMapExt_apply hφ])

omit [NormedSpace ℝ E] in
private theorem continuousOn_chartMapExt (hφ : φ ∈ Y.charts) (hU : IsOpen U)
    (hg : ContinuousOn g U) : ContinuousOn (chartMapExt φ g) (φ.prodMap E '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [← (isOpenEmbedding_prodMap hφ).continuousAt_iff]
  exact (continuous_fst.fst.continuousAt.prodMk
    ((Y.str.isOpenEmbedding_map hφ).continuous.continuousAt.comp
      (hg.continuousAt (hU.mem_nhds hx)))).congr
        (Eventually.of_forall fun w => (chartMapExt_apply hφ w).symm)

/-- The partial family given by inverse conically smooth maps of open parts of a basic over the
parameters. -/
def PartialFamily.ofChart (hφ : φ ∈ Y.charts) (hU : IsOpen U) (hV : IsOpen V)
    (hg : conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U g)
    (hh : conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) V h)
    (hgV : ∀ x ∈ U, ((x.1.1, (g x).1), (g x).2) ∈ V)
    (hhU : ∀ x ∈ V, ((x.1.1, (h x).1), (h x).2) ∈ U)
    (hhg : ∀ x ∈ U, h ((x.1.1, (g x).1), (g x).2) = (x.1.2, x.2))
    (hgh : ∀ x ∈ V, g ((x.1.1, (h x).1), (h x).2) = (x.1.2, x.2)) : PartialFamily E Y where
  toFun := chartMapExt φ g
  invFun := chartMapExt φ h
  source := φ.prodMap E '' U
  target := φ.prodMap E '' V
  map_source' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hgV x hx, (chartMapExt_apply (g := g) hφ x).symm⟩
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hhU x hx, (chartMapExt_apply (g := h) hφ x).symm⟩
  left_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [chartMapExt_apply hφ, show (x.1.1, φ.map (g x)) = φ.prodMap E ((x.1.1, (g x).1), (g x).2)
      from rfl, chartMapExt_apply hφ, hhg x hx]
    rfl
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [chartMapExt_apply hφ, show (x.1.1, φ.map (h x)) = φ.prodMap E ((x.1.1, (h x).1), (h x).2)
      from rfl, chartMapExt_apply hφ, hgh x hx]
    rfl
  open_source := (isOpenEmbedding_prodMap hφ).isOpenMap _ hU
  open_target := (isOpenEmbedding_prodMap hφ).isOpenMap _ hV
  continuousOn_toFun := continuousOn_chartMapExt hφ hU hg.continuousOn
  continuousOn_invFun := continuousOn_chartMapExt hφ hV hh.continuousOn
  fst_apply' := by
    rintro _ ⟨x, -, rfl⟩
    show (chartMapExt φ g (φ.prodMap E x)).1 = _
    rw [chartMapExt_apply hφ]
    rfl
  smooth' := smooth_chartMapExt hφ hg
  smooth_symm' := smooth_chartMapExt hφ hh

end OfChart

end Topology
