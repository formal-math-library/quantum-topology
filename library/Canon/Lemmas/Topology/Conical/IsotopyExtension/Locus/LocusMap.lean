/-
The motion of a cone-locus under an isotopy.
-/
import Canon.Lemmas.Topology.Conical.ContDiff
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Read
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves

/-!
# The motion of a cone-locus under an isotopy

Where a conically smooth map takes cone-locus to cone-locus it does so nearby, by a smooth map.
As an isotopy starts at the identity, it moves the cone-locus of a chart in itself for as long as
the points stay in the chart, by a smooth motion.

## Main results

* `Topology.ConicalLevel.SmoothOn.contDiffOn_locus`.
* `Topology.PartialFamily.StartsAtId.exists_locusMotion`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

namespace ConicalLevel.SmoothOn

variable {S S' : StratifiedSpace.{0}} {a : ConicallySmoothStructure S}
  {b : ConicallySmoothStructure S'} {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (P × OpenCone S.carrier)}
  {g : P × OpenCone S.carrier → F × OpenCone S'.carrier}

/-- The points of the cone-locus which go to the cone-locus form an open set. -/
theorem isOpen_locus (hU : IsOpen U) (h : conicallySmoothLevel.SmoothOn a b P F U g) :
    IsOpen {p | (p, OpenCone.apex) ∈ U ∧ (g (p, OpenCone.apex)).2 = OpenCone.apex} := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hgp⟩ => ?_
  obtain ⟨W, hW, hpW, hk⟩ := h.exists_along p hp hgp
  refine mem_of_superset (((hU.inter hW).preimage
    (continuous_id.prodMk continuous_const)).mem_nhds ⟨hp, hpW⟩) fun q hq => ⟨hq.1, ?_⟩
  exact (hk 1).2.1 q hq

/-- Over a preconnected part of the cone-locus either all points or none go to the cone-locus. -/
theorem snd_eq_apex_of_isPreconnected (hU : IsOpen U)
    (h : conicallySmoothLevel.SmoothOn a b P F U g) {V : Set P} (hV : IsPreconnected V)
    (hVU : ∀ p ∈ V, (p, OpenCone.apex) ∈ U) {p₀ : P} (hp₀ : p₀ ∈ V)
    (h₀ : (g (p₀, OpenCone.apex)).2 = OpenCone.apex) :
    ∀ p ∈ V, (g (p, OpenCone.apex)).2 = OpenCone.apex := by
  let c : P → ℝ≥0 := fun p => OpenCone.radius (g (p, OpenCone.apex)).2
  have hV' : IsOpen {p : P | (p, OpenCone.apex) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hgc : ContinuousOn g U := by
    rw [ConicalLevel.SmoothOn.eq_1] at h
    exact h.1
  have hc : ContinuousOn c {p : P | (p, OpenCone.apex) ∈ U} :=
    OpenCone.continuous_radius.comp_continuousOn (continuous_snd.comp_continuousOn
      (hgc.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hp => hp))
  intro p hp
  by_contra hne
  obtain ⟨q, -, hq, hq'⟩ := hV _ _ (h.isOpen_locus hU)
    (hc.isOpen_inter_preimage hV' (isOpen_Ioi (a := 0)))
    (fun q hq => (eq_or_ne (g (q, OpenCone.apex)).2 OpenCone.apex).imp (fun h1 => ⟨hVU q hq, h1⟩)
      fun h1 => ⟨hVU q hq, pos_iff_ne_zero.2 fun h2 => h1 (OpenCone.radius_eq_zero_iff.1 h2)⟩)
    ⟨p₀, hp₀, hVU _ hp₀, h₀⟩
    ⟨p, hp, hVU _ hp, pos_iff_ne_zero.2 fun h2 => hne (OpenCone.radius_eq_zero_iff.1 h2)⟩
  exact (ne_of_gt (show 0 < c q from hq'.2)) (by simp [c, hq.2])

/-- Where a conically smooth map takes cone-locus to cone-locus it is smooth. -/
theorem contDiffOn_locus [FiniteDimensional ℝ P] (hU : IsOpen U)
    (h : conicallySmoothLevel.SmoothOn a b P F U g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1)
      {p | (p, OpenCone.apex) ∈ U ∧ (g (p, OpenCone.apex)).2 = OpenCone.apex} := by
  refine contDiffOn_infty.2 fun k => contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨W, hW, hpW, hk⟩ := h.exists_along p hp.1 hp.2
  exact ⟨{q | (q, OpenCone.apex) ∈ W}, hW.preimage (continuous_id.prodMk continuous_const), hpW,
    ((hk k).contDiffOn (hU.inter hW)).mono fun q hq => ⟨hq.1.1, hq.2⟩⟩

end ConicalLevel.SmoothOn

namespace PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- The inverse of an isotopy which starts at the identity starts at it. -/
protected theorem StartsAtId.symm {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) :
    H.symm.StartsAtId := fun e y hy => by
  have h := H.mk_symm_fn_mem_source hy
  exact (hH e _ h).symm.trans (H.fn_symm_fn hy)

variable [FiniteDimensional ℝ E]
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **The motion of a cone-locus**: while the points of the cone-locus of a chart stay in the
chart, an isotopy moves them along the cone-locus, smoothly. -/
theorem StartsAtId.exists_locusMotion {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId)
    (hφ : φ ∈ Y.charts) {a : ℝ} (ha : 0 < a) {V : Set E}
    {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
    (hs : ∀ τ ∈ Ioo (-a) a, ∀ e ∈ V, ∀ q ∈ B, ((τ, e), φ.map (q, OpenCone.apex)) ∈ H.source ∧
      H.fn ((τ, e), φ.map (q, OpenCone.apex)) ∈ range φ.map) :
    ∃ u : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim),
      ContDiffOn ℝ (⊤ : ℕ∞) u ((Ioo (-a) a ×ˢ V) ×ˢ B) ∧
      (∀ τ ∈ Ioo (-a) a, ∀ e ∈ V, ∀ q ∈ B,
        H.fn ((τ, e), φ.map (q, OpenCone.apex)) = φ.map (u ((τ, e), q), OpenCone.apex)) ∧
      ∀ e ∈ V, ∀ q ∈ B, u ((0, e), q) = q := by
  have := Y.str.compactSpace_link hφ
  set O : Set (((ℝ × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
    φ.prodMap (ℝ × E) ⁻¹' (H.source ∩ H.fn ⁻¹' range φ.map)
  have hO : IsOpen O := (H.continuousOn_fn.isOpen_inter_preimage H.open_source
    (Y.str.isOpenEmbedding_map hφ).isOpen_range).preimage (continuous_prodMap hφ)
  have hg := H.smooth.smoothOn_read (E := ℝ × E) hφ
  have h0 : ∀ e ∈ V, ∀ q ∈ B,
      φ.read H.fn (((0, e), q), OpenCone.apex) = (q, OpenCone.apex) := fun e he q hq =>
    BasicChart.read_eq hφ (hH e _ (hs 0 ⟨neg_lt_zero.2 ha, ha⟩ e he q hq).1)
  have hlocus : ∀ τ ∈ Ioo (-a) a, ∀ e ∈ V, ∀ q ∈ B,
      (φ.read H.fn (((τ, e), q), OpenCone.apex)).2 = OpenCone.apex := by
    intro τ hτ e he q hq
    refine ConicalLevel.SmoothOn.snd_eq_apex_of_isPreconnected hO hg
      (V := (fun t : ℝ => ((t, e), q)) '' Ioo (-a) a)
      (isPreconnected_Ioo.image _ (by fun_prop)) (p₀ := ((0, e), q)) ?_
      ⟨0, ⟨neg_lt_zero.2 ha, ha⟩, rfl⟩ (by rw [h0 e he q hq]) _ ⟨τ, hτ, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hs t ht e he q hq
  refine ⟨fun p => (φ.read H.fn (p, OpenCone.apex)).1,
    (ConicalLevel.SmoothOn.contDiffOn_locus hO hg).mono
      fun p hp => ⟨hs _ hp.1.1 _ hp.1.2 _ hp.2, hlocus _ hp.1.1 _ hp.1.2 _ hp.2⟩,
    fun τ hτ e he q hq => ?_, fun e he q hq => by simp [h0 e he q hq]⟩
  refine (BasicChart.map_read (x := (((τ, e), q), OpenCone.apex))
    (hs τ hτ e he q hq).2).symm.trans (congrArg φ.map ?_)
  exact Prod.ext rfl (hlocus τ hτ e he q hq)

end PartialFamily

end Topology
