import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicNear
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# Two taming maps give isotopic knots

Two maps that make a clasper tame differ, on each compact set that misses the associated link, by
an orientation-preserving diffeomorphism: both can be moved to gluings on the same thin tubes
without being changed on the set. In space such a diffeomorphism is the end of an ambient isotopy,
and it can be taken to fix the outside of any open set that holds the region of the clasper.

## Main results

* `Canon.GraphClasper.IsTamingMap.exists_diffeomorph`
* `Canon.GraphClasper.IsTamingMap.isotopicNear`, `Canon.GraphClasper.IsTamingMap.knot_type_eq`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper
open UnknotTube (V)
open BorromeanTubes (squeeze)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o} {ψ ψ' : M → M}

/-- Two taming maps differ, on a closed set that misses the associated link, by a diffeomorphism
that preserves orientation. -/
theorem IsTamingMap.exists_diffeomorph (h : G.IsTamingMap ψ) (h' : G.IsTamingMap ψ') {A : Set M}
    (hA : IsClosed A) (hd : ∀ i, Disjoint (G.halfEdgeImage i hairpin) A) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o o Φ ∧ ∀ x ∈ A, Φ (ψ x) = ψ' x := by
  obtain ⟨κ, hκ, hκτ⟩ := G.exists_canonicalLink
  obtain ⟨ε, hε, hl, hW, hc⟩ := hκ.1.exists_squeeze (W := fun _ => Aᶜ)
    (fun _ => hA.isOpen_compl) fun i => by
      rw [(hκ.2 i).2.1]
      exact (hd i).subset_compl_right
  set κ' : Fin G.numEdges × Bool → Circle × ℂ → M :=
    fun i => κ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)
  have hsqueeze : ∀ i (w : ℂ), (squeeze (ε i) w).im = 0 → w.im = 0 := fun i w hw => by
    have hs : √(1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simpa [squeeze, OpenPartialHomeomorph.univUnitBall_apply, (hε i).ne', hs] using hw
  have key : ∀ {χ : M → M}, G.IsTamingMap χ →
      ∃ σ χ', IsFramedSurgeryGluing o o κ' σ χ' ∧ ∀ x ∈ A, χ' x = χ x := by
    rintro χ ⟨τ, σ, hτ, g, -⟩
    have hcore : ∀ i, coreCircle (τ i) = coreCircle (κ' i) := fun i => by
      rw [(hτ.2 i).2.1, hc i, (hκ.2 i).2.1]
    have hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ i (z, (t : ℂ)) ∈ κ' i '' {q | q.2.im = 0} := by
      intro i z
      have h0 : τ i (z, ((0 : ℝ) : ℂ)) ∈ range (κ' i) := by
        rw [Complex.ofReal_zero]
        exact coreCircle_subset_range _ (hcore i ▸ ⟨z, rfl⟩)
      have hcont : Continuous fun t : ℝ => τ i (z, (t : ℂ)) :=
        (hτ.1.tube i).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk Complex.continuous_ofReal)
      filter_upwards [hκτ hτ.1.tube (fun i => (hτ.2 i).2.1) (fun i z => by
          filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
          exact (hτ.2 i).2.2 z t ht) i z,
        hcont.continuousAt.eventually_mem ((hl.tube i).isOpenEmbedding.isOpen_range.mem_nhds h0)]
        with t ⟨q, hq, hqt⟩ ⟨q', hq'⟩
      have e : q = (q'.1, squeeze (ε i) q'.2) :=
        (hκ.1.tube i).isOpenEmbedding.injective (hqt.trans hq'.symm)
      exact ⟨q', hsqueeze i _ (congrArg (fun p : Circle × ℂ => p.2.im) e ▸ hq), hq'⟩
    obtain ⟨σ', χ', g', hfix⟩ := g.exists_eqOn hl hcore hplane
    exact ⟨σ', χ', g', fun x hx => hfix x fun i hi => hW i hi hx⟩
  obtain ⟨σ, χ, g, hχ⟩ := key h
  obtain ⟨σ', χ', g', hχ'⟩ := key h'
  obtain ⟨Φ, hΦ, hΦψ⟩ := g.exists_diffeomorph g'
  refine ⟨Φ, hΦ, fun x hx => ?_⟩
  rw [← hχ x hx, ← hχ' x hx]
  refine hΦψ x fun hm => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (hd i) ((hκ.2 i).2.1.subset ((hc i).subset hi)) hx

/-- Two taming maps carry a knot in space that misses the associated link to knots that are
isotopic near the clasper. -/
theorem IsTamingMap.isotopicNear {G : GraphClasper (standardOrientation 3)} {ψ ψ' : V → V}
    (h : G.IsTamingMap ψ) (h' : G.IsTamingMap ψ') {K K₁ K₂ : Knot}
    (hd : ∀ i, Disjoint (G.halfEdgeImage i hairpin) (range K.curve))
    {A : Set V} (hA : G.region ⊆ A)
    (h₁ : K₁.curve = ψ ∘ K.curve) (h₂ : K₂.curve = ψ' ∘ K.curve) :
    K₁.IsotopicNear A K₂ := by
  have hcl : IsClosed (range K.curve) :=
    (K.periodic_curve.compact_of_continuous one_ne_zero K.contDiff_curve.continuous).isClosed
  refine Knot.IsotopicNear.of_diffeomorph fun W hW hAW => ?_
  -- the outside of an open set about the region may be kept as well
  obtain ⟨Φ, hΦ, hΦψ⟩ := h.exists_diffeomorph h' (hcl.union hW.isClosed_compl) fun i =>
    disjoint_union_right.2 ⟨hd i, disjoint_compl_right.mono_left
      ((halfEdgeImage_subset subset_union_left i).trans (hA.trans hAW))⟩
  have hdet : 0 < (fderiv ℝ Φ 0).det := by
    have h0 : PreservesOrientation (differential (𝓡 3) (𝓡 3) Φ 0).toLinearMap
        ((standardOrientation 3).orient 0) ((standardOrientation 3).orient (Φ 0)) := hΦ 0
    rw [differential, mfderiv_eq_fderiv] at h0
    exact (preservesOrientation_self_iff_det_pos _ _).1 h0
  obtain ⟨_, _, -, -, hout⟩ := h
  obtain ⟨_, _, -, -, hout'⟩ := h'
  refine ⟨Φ, hdet, fun x hx => ?_, fun t => ?_⟩
  · have hxr : x ∉ G.region := fun hm => hx (hAW (hA hm))
    conv_lhs => rw [← hout x hxr]
    exact (hΦψ x (.inr hx)).trans (hout' x hxr)
  · rw [h₁, h₂]
    exact hΦψ _ (.inl (mem_range_self t))

/-- Two taming maps carry a knot in space that misses the associated link to knots of one type. -/
theorem IsTamingMap.knot_type_eq {G : GraphClasper (standardOrientation 3)} {ψ ψ' : V → V}
    (h : G.IsTamingMap ψ) (h' : G.IsTamingMap ψ') {K K₁ K₂ : Knot}
    (hd : ∀ i, Disjoint (G.halfEdgeImage i hairpin) (range K.curve))
    (h₁ : K₁.curve = ψ ∘ K.curve) (h₂ : K₂.curve = ψ' ∘ K.curve) : K₁.type = K₂.type :=
  (h.isotopicNear h' hd subset_rfl h₁ h₂).type_eq

end Canon.GraphClasper

end
