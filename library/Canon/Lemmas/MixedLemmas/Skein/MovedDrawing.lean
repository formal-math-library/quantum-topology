/-
A link drawn by disjoint curves moves along with the curves.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Isotopic diagrams draw isotopic links

An isotopy of a marked surface that carries a diagram to another one carries, at all heights at
once, each link drawn by the curves of the first diagram to a link drawn by those of the second: the
flow that pushes the first link is conjugated by the end of the isotopy.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.conj`: conjugates of forward flows.
* `MixedLemmas.Skein.IsDrawnBy.exists_isotopicB`: isotopic diagrams draw isotopic links.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ : ℝ → F → F}

/-- A forward flow stays one when it is conjugated by a diffeomorphism which preserves the
orientation and fixes the marked points. -/
theorem IsForwardFlow.conj (h : IsForwardFlow o B φ) {f : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hf : o.Preserves o f) (hB : ∀ b ∈ B, f b = b) :
    IsForwardFlow o B fun t x => f (φ t (f.symm x)) := by
  obtain ⟨h1, h2, h3, ψ, hψ, hd, hfix, hmov⟩ := h
  have hfb : ∀ b : B, f.symm b = b := fun b =>
    f.injective ((f.apply_symm_apply _).trans (hB b b.2).symm)
  refine ⟨f.contMDiff.comp (h1.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd))),
    fun x => by simp [h2], fun s t x => by simp [h3], fun b => f ∘ ψ b, fun b => ?_,
    fun b b' hne => ?_, fun t x hx => ?_, fun b t ht => ?_⟩
  · obtain ⟨⟨hψs, hψo, hψi, hψb⟩, hψ0⟩ := hψ b
    refine ⟨⟨f.contMDiff.comp hψs, fun x => (hf _).comp (hψo x) (f.contMDiff.mdifferentiableAt
      (by simp)) (hψs.mdifferentiableAt (by simp)), f.injective.comp_injOn hψi, fun x => ?_⟩,
      (congrArg f hψ0).trans (hB b b.2)⟩
    rw [← hψb x]
    exact SurfaceDiagram.isBoundaryPoint_homeomorph_iff f.toHomeomorph (ψ b x)
  · show Disjoint (f ∘ ψ b '' _) (f ∘ ψ b' '' _)
    rw [image_comp, image_comp]
    exact (disjoint_image_iff f.injective).2 (hd hne)
  · refine (congrArg f (hfix t _ fun b ⟨y, hy, e⟩ => hx b ⟨y, hy, ?_⟩)).trans (f.apply_symm_apply x)
    exact (congrArg f e).trans (f.apply_symm_apply x)
  · obtain ⟨y, hy, hy0, hy1, e⟩ := hmov b t ht
    exact ⟨y, hy, hy0, hy1, congrArg f ((congrArg (φ t) (hfb b)).trans e)⟩

/-- A crossing moves along with a diffeomorphism of the surface that preserves the orientation. -/
theorem IsCrossingOf.map {D D' : SurfaceDiagram B} {K : Set (F × ℝ)} {x y : F × ℝ}
    (h : IsCrossingOf o D K x y) {f : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F} (hf : o.Preserves o f)
    (hD : SurfaceDiagram.IsImage f D D') :
    IsCrossingOf o D' (Prod.map f id '' K) (Prod.map f id x) (Prod.map f id y) := by
  obtain ⟨e, he, hx, hx0, ho, hc, hm, hK, hK'⟩ := h
  have hev : ∀ {z : F × ℝ} {P : F × ℝ → Prop}, (∀ᶠ w in 𝓝[K] z, P w) →
      ∀ᶠ w in 𝓝[Prod.map f (id : ℝ → ℝ) '' K] Prod.map f id z, P (Prod.map f.symm id w) := by
    intro z P hP
    have hinv : ∀ w : F × ℝ, Prod.map f.symm id (Prod.map f (id : ℝ → ℝ) w) = w := fun w =>
      Prod.ext (f.symm_apply_apply w.1) rfl
    refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_).eventually hP
    · have h1 := ((f.symm.continuous.prodMap continuous_id).tendsto (Prod.map f (id : ℝ → ℝ) z))
      rw [hinv] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨w, hw, rfl⟩
      rwa [hinv]
  refine ⟨f.symm.toHomeomorph.transOpenPartialHomeomorph e, he.comp_diffeomorph f.symm, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa using hx
  · simpa using hx0
  · have h1 : f.symm (f x.1) = x.1 := f.symm_apply_apply x.1
    refine Manifold.Orientation.PreservesAt.comp (g := e) (f := f.symm) (h1.symm ▸ ho)
      (hf.diffeomorph_symm (f x.1)) (h1.symm ▸ ?_) (f.symm.contMDiff.mdifferentiableAt (by simp))
    exact (he.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  · refine (SurfaceDiagram.image_inter_source_eq_iff _ _ _).2 fun q hq => ?_
    have hq' : f.symm q ∈ e.source := by simpa using hq
    rw [← hD.1, f.image_eq_preimage_symm, mem_preimage,
      (SurfaceDiagram.image_inter_source_eq_iff _ _ _).1 hc _ hq']
    simp
  · refine (hD.mark_iff f.toHomeomorph x.1
      {q | 0 < (f.symm.toHomeomorph.transOpenPartialHomeomorph e) q 0 *
        (f.symm.toHomeomorph.transOpenPartialHomeomorph e) q 1}).2 ?_
    rw [hm, SurfaceDiagram.germ_eq_iff]
    exact Filter.Eventually.of_forall fun q => by simp
  · exact hev hK
  · exact hev hK'

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A flat band stays flat under the diffeomorphisms of the surface. -/
theorem isFlatBand_map {g : ℝ × ℝ → F × ℝ} (hg : IsFlatBand (𝓡∂ 2) g) (f : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) :
    IsFlatBand (𝓡∂ 2) fun p => Prod.map f id (g p) := by
  intro p hp
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p := by
    by_contra h
    have h1 := hg p hp
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h] at h1
    exact one_ne_zero (congrArg Prod.fst (h1 (a₁ := (1, 0)) (a₂ := 0) rfl))
  have h1 := mfderiv_comp_mfderivWithin p (f.contMDiff.mdifferentiableAt (by simp)) hd
    (TangleStack.uniqueMDiffOn_bandRect p hp)
  show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f ∘ fun q => (g q).1) bandRect p)
  rw [h1]
  exact (((f.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective).comp
    (hg p hp)

/-- **A diagram of a link moves along with the link** under a diffeomorphism of the surface that
preserves the orientation. -/
theorem IsDiagramOf.map {D D' : SurfaceDiagram B} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsDiagramOf o D c a) {f : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hf : o.Preserves o f) (hD : SurfaceDiagram.IsImage f D D') :
    IsDiagramOf o D' (fun i p => Prod.map f id (c i p)) fun j p => Prod.map f id (a j p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hcore := relCoreSet_comp (Prod.map f (id : ℝ → ℝ)) c a
  refine ⟨fun i => isFlatBand_map (h1 i) f, fun j => isFlatBand_map (h2 j) f, h3, ?_, ?_⟩
  · rw [hcore, ← hD.1, h4, image_image, image_image]
    rfl
  · rw [hcore]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e hlt
    exact (h5 x hx y hy (f.injective e) hlt).map hf hD

/-- **Isotopic diagrams draw isotopic links**: an isotopy from the diagram `D` to the diagram `D'`
moves each link with the diagram `D` to a link with the diagram `D'`. -/
theorem IsDrawnBy.exists_isotopicB {L : MarkedLink (𝓡∂ 2) B} {D D' : SurfaceDiagram B}
    (h : IsDrawnBy o L D) (hD : D.IsotopicB D') :
    ∃ L' : MarkedLink (𝓡∂ 2) B, IsDrawnBy o L' D' ∧ L.IsotopicB L' := by
  obtain ⟨Φ, hΦ, hΦ0, hΦB, him⟩ := SurfaceDiagram.isotopic_iff.1 hD
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, he, hd⟩ := h
  set f : ℝ → F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F := SurfaceDiagram.timeDiffeo Φ hΦ
  have hfB : ∀ t, ∀ b ∈ B, f t b = b := fun t b hb => congrArg Prod.snd (hΦB t b hb)
  have hf0 : ∀ x, f 0 x = x := fun x => congrArg Prod.snd (hΦ0 x)
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => f p.1 p.2 :=
    contMDiff_snd.comp Φ.contMDiff
  have hfo : o.Preserves o (f 1) :=
    o.preserves_of_diffeomorph_family f hfs (Diffeomorph.ext hf0) 1
  have hfp : ∀ t, IsMarkedLinkParam (𝓡∂ 2) B (fun i => Prod.map (f t) (id : ℝ → ℝ) ∘ c i)
      fun j => Prod.map (f t) (id : ℝ → ℝ) ∘ a j := fun t => by
    refine hp.map (f t).contMDiff (f t).injective (fun x => ?_)
      (SurfaceDiagram.isBoundaryPoint_homeomorph_iff (f t).toHomeomorph) fun x => ⟨fun hx => ?_,
        fun hx => (hfB t x hx).symm ▸ hx⟩
    · exact (((f t).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
    · rwa [← (f t).injective (hfB t _ hx)]
  have hpush : ∀ x : F × ℝ, fibrePush (fun t x => f 1 (φ t ((f 1).symm x))) (η ∘ (f 1).symm)
      (Prod.map (f 1) id x) = Prod.map (f 1) id (fibrePush φ η x) := fun x => by
    have h1 : push (fun t x => f 1 (φ t ((f 1).symm x))) (Prod.map (f 1) id x) = f 1 (push φ x) :=
      congrArg (fun y => f 1 (φ _ y)) ((f 1).symm_apply_apply x.1)
    rw [fibrePush, h1, Function.comp_apply, (f 1).symm_apply_apply]
    rfl
  have hmem : ∀ x ∈ B, f 1 x ∈ B := fun x hx => (hfB 1 x hx).symm ▸ hx
  refine ⟨⟨_, n, m, _, _, hfp 1, rfl⟩, ⟨_, η ∘ (f 1).symm, n, m, _, _, hφ.conj hfo (hfB 1),
    hη.comp (f 1).symm.contMDiff, hfp 1, rfl, fun j => ⟨hmem _ (he j).1, hmem _ (he j).2⟩, ?_⟩,
    n, m,
    fun t i => Prod.map (f t) (id : ℝ → ℝ) ∘ c i, fun t j => Prod.map (f t) (id : ℝ → ℝ) ∘ a j,
    ⟨fun i => ?_, fun j => ?_⟩, fun t _ => hfp t, ?_, rfl⟩
  · simp only [Function.comp_apply, hpush]
    exact hd.map hfo him
  · have h1 := (hp.1.1.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff
    exact (hfs.comp (contDiff_fst.contMDiff.prodMk (contMDiff_fst.comp h1))).prodMk
      (contMDiff_snd.comp h1)
  · have h1 := (hp.1.2.1 j).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn
      fun p (hp : p ∈ univ ×ˢ bandRect) => hp.2
    exact (hfs.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (contMDiff_fst.comp_contMDiffOn h1))).prodMk (contMDiff_snd.comp_contMDiffOn h1)
  · have h1 : Prod.map (f 0) (id : ℝ → ℝ) = id := funext fun x => Prod.ext (hf0 x.1) rfl
    simp only [h1, Function.id_comp]
    exact hL

end MixedLemmas.Skein
