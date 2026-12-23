/-
Smooth annuli between curves and smooth primitive diagrams: basic facts.
-/
import Canon.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Smooth primitive diagrams: basic facts

Facts about `Surface.CoboundSmoothAnnulus` and `Surface.IsSmoothPrimitiveDiagram`.

## Main results

* `Surface.isInteriorPoint_of_injective_mfderiv`: a smooth map of the plane into a surface whose
  differential is injective at a point sends that point into the interior of the surface.
* `Surface.CoboundSmoothAnnulus.isSmoothSimpleClosedCurve_left`, `_right`, `.symm`, `.disjoint`,
  `Surface.not_coboundSmoothAnnulus_self`: the two curves that cobound a smooth annulus are
  disjoint smooth simple closed curves, and the relation is symmetric and irreflexive.
* `Surface.CoboundSmoothAnnulus.image`: diffeomorphisms of the surface preserve the relation.
* `Surface.isSmoothPrimitiveDiagram_empty`,
  `Surface.IsSmoothSimpleClosedCurve.isSmoothPrimitiveDiagram`: the empty diagram and a single
  curve that bounds no smooth disc are smooth primitive diagrams.
* `Surface.isSmoothPrimitiveDiagram_iff_exists_family`: a smooth primitive diagram is a finite
  family of pairwise disjoint smooth simple closed curves, none bounding a smooth disc and no two
  cobounding a smooth annulus.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Immersed planes lie in the interior -/

omit [T2Space F] in
/-- A smooth map of the plane into a surface whose differential is injective at a point sends
that point into the interior of the surface: near the point it is a diffeomorphism onto an open
subset of the surface. -/
theorem isInteriorPoint_of_injective_mfderiv {f : ℝ × ℝ → F}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f) {p : ℝ × ℝ}
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p)) :
    (𝓡∂ 2).IsInteriorPoint (f p) := by
  have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p) :=
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f p).toLinearMap) hfin).1 h⟩
  have hp : 𝓘(ℝ, ℝ × ℝ).IsInteriorPoint p :=
    BoundarylessManifold.isInteriorPoint
  obtain ⟨Φ, hpΦ, heq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (by simp) hp (Filter.Eventually.of_forall fun y => hf y) hbij
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq hfin
  refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) (f p)).2
    ⟨Φ.symm.toOpenPartialHomeomorph.trans L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  rw [heq hpΦ]
  simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Set.preimage_univ, Set.inter_univ]
  exact Φ.map_source hpΦ

/-! ### Curves that cobound a smooth annulus -/

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the inclusion of a horizontal line into the plane is injective. -/
theorem injective_mfderiv_prodMk_const (t₀ s : ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, t₀)) s) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (s, t₀)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst.contMDiff
  exact Skein.injective_mfderiv_of_leftInverse (g := Prod.fst)
    (hι.mdifferentiableAt (by simp)) (hfst.mdifferentiableAt (by simp)) fun _ => rfl

/-- Each level of a smooth annulus is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_level {f : ℝ × ℝ → F}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (himm : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t)))
    (hinj : ∀ s s', ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      f (s, t) = f (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsSmoothSimpleClosedCurve (Set.range fun s => f (s, t₀)) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (s, t₀)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun s => f (s, t₀), hf.comp hι, fun s => hper s t₀, fun s => ?_,
    fun s s' h => (hinj s s' t₀ ht₀ t₀ ht₀ h).2, fun s => ?_, rfl⟩
  · have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => f (s, t₀)) s =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t₀)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, t₀)) s) :=
      mfderiv_comp s ((hf _).mdifferentiableAt (by simp)) ((hι s).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (himm s t₀ ht₀).comp (injective_mfderiv_prodMk_const t₀ s)
  · exact isInteriorPoint_of_injective_mfderiv hf (himm s t₀ ht₀)

/-- The first of two curves that cobound a smooth annulus is a smooth simple closed curve. -/
theorem CoboundSmoothAnnulus.isSmoothSimpleClosedCurve_left {S S' : Set F}
    (h : CoboundSmoothAnnulus S S') : IsSmoothSimpleClosedCurve S := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, -⟩ := h
  exact isSmoothSimpleClosedCurve_level hf hper himm hinj ⟨le_rfl, zero_le_one⟩

/-- The second of two curves that cobound a smooth annulus is a smooth simple closed curve. -/
theorem CoboundSmoothAnnulus.isSmoothSimpleClosedCurve_right {S S' : Set F}
    (h : CoboundSmoothAnnulus S S') : IsSmoothSimpleClosedCurve S' := by
  obtain ⟨f, hf, hper, himm, hinj, -, rfl⟩ := h
  exact isSmoothSimpleClosedCurve_level hf hper himm hinj ⟨zero_le_one, le_rfl⟩

/-- Two curves that cobound a smooth annulus are disjoint. -/
theorem CoboundSmoothAnnulus.disjoint {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    Disjoint S S' := by
  obtain ⟨f, -, -, -, hinj, rfl, rfl⟩ := h
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
  exact zero_ne_one ((hinj s s' 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ hs'.symm).1)

/-- No curve cobounds a smooth annulus with itself. -/
theorem not_coboundSmoothAnnulus_self (S : Set F) : ¬ CoboundSmoothAnnulus S S := fun h => by
  have hd := h.disjoint
  obtain ⟨f, -, -, -, -, rfl, -⟩ := h
  exact Set.disjoint_left.1 hd (Set.mem_range_self (0 : ℝ)) (Set.mem_range_self (0 : ℝ))

/-- Cobounding a smooth annulus is a symmetric relation: turn the annulus over. -/
theorem CoboundSmoothAnnulus.symm {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    CoboundSmoothAnnulus S' S := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, rfl⟩ := h
  have hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.1, 1 - p.2)) :=
    (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun p => f (p.1, 1 - p.2), hf.comp hτ, fun s t => hper s (1 - t), fun s t ht => ?_,
    fun s s' t ht t' ht' hh => ?_, ?_, ?_⟩
  · have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p : ℝ × ℝ => f (p.1, 1 - p.2))
          (s, t) = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, 1 - t)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
            (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (s, t)) :=
      mfderiv_comp (s, t) ((hf _).mdifferentiableAt (by simp))
        ((hτ _).mdifferentiableAt (by simp))
    rw [hcomp]
    refine (himm s (1 - t) (hmem t ht)).comp ?_
    exact Skein.injective_mfderiv_of_leftInverse (g := fun p : ℝ × ℝ => (p.1, 1 - p.2))
      ((hτ _).mdifferentiableAt (by simp)) ((hτ _).mdifferentiableAt (by simp))
      fun p => by simp
  · obtain ⟨h1, h2⟩ := hinj s s' (1 - t) (hmem t ht) (1 - t') (hmem t' ht') hh
    exact ⟨by linarith, h2⟩
  · simp
  · simp

/-- The images under a diffeomorphism of the surface of two curves that cobound a smooth annulus
cobound a smooth annulus. -/
theorem CoboundSmoothAnnulus.image {S S' : Set F} (h : CoboundSmoothAnnulus S S')
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : CoboundSmoothAnnulus (φ '' S) (φ '' S') := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, rfl⟩ := h
  refine ⟨fun p => φ (f p), φ.contMDiff.comp hf, fun s t => congrArg φ (hper s t),
    fun s t ht => ?_, fun s s' t ht t' ht' hh => hinj s s' t ht t' ht' (φ.injective hh),
    (Set.range_comp φ fun s => f (s, 0)), (Set.range_comp φ fun s => f (s, 1))⟩
  have hφd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ (f (s, t)) :=
    φ.contMDiff.mdifferentiableAt (by simp)
  have hφsd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ.symm (φ (f (s, t))) :=
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => φ (f p)) (s, t) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (f (s, t))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t)) :=
    mfderiv_comp (s, t) hφd ((hf _).mdifferentiableAt (by simp))
  rw [hcomp]
  exact (Skein.injective_mfderiv_of_leftInverse hφd hφsd φ.symm_apply_apply).comp (himm s t ht)

/-- A diffeomorphism of the surface preserves the pairs of curves that cobound a smooth
annulus. -/
theorem coboundSmoothAnnulus_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (S S' : Set F) :
    CoboundSmoothAnnulus (φ '' S) (φ '' S') ↔ CoboundSmoothAnnulus S S' := by
  refine ⟨fun h => ?_, fun h => h.image φ⟩
  have h' := h.image φ.symm
  rwa [Set.image_image, Set.image_image,
    show (fun x => φ.symm (φ x)) = id from funext φ.symm_apply_apply, Set.image_id,
    Set.image_id] at h'

/-! ### Smooth primitive diagrams -/

/-- The empty set is a smooth primitive diagram. -/
theorem isSmoothPrimitiveDiagram_empty : IsSmoothPrimitiveDiagram (∅ : Set F) :=
  ⟨isSmoothMulticurve_empty, fun _ _ hS _ hSc _ =>
    absurd (Set.subset_empty_iff.1 hS ▸ hSc) not_isSmoothSimpleClosedCurve_empty⟩

/-- A smooth primitive diagram is a smooth multicurve. -/
theorem IsSmoothPrimitiveDiagram.isSmoothMulticurve {C : Set F}
    (h : IsSmoothPrimitiveDiagram C) : IsSmoothMulticurve C :=
  h.1

/-- A smooth simple closed curve contained in a smooth simple closed curve is the whole curve. -/
theorem IsSmoothSimpleClosedCurve.eq_of_subset {S T : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hT : IsSmoothSimpleClosedCurve T) (hTS : T ⊆ S) : T = S :=
  Annulus.eq_of_subset hS.isSimpleClosedCurve hT.isSimpleClosedCurve hTS

/-- A smooth simple closed curve that bounds no smooth disc is a smooth primitive diagram. -/
theorem IsSmoothSimpleClosedCurve.isSmoothPrimitiveDiagram {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hd : ¬ BoundsSmoothDisk S) :
    IsSmoothPrimitiveDiagram S := by
  refine ⟨hS.isSmoothMulticurve hd, fun T T' hT hT' hT1 hT1' h => ?_⟩
  rw [hS.eq_of_subset hT1 hT, hS.eq_of_subset hT1' hT'] at h
  exact not_coboundSmoothAnnulus_self S h

/-- A curve that bounds a smooth disc is not a smooth primitive diagram. -/
theorem BoundsSmoothDisk.not_isSmoothPrimitiveDiagram {S : Set F} (hS : BoundsSmoothDisk S) :
    ¬ IsSmoothPrimitiveDiagram S := fun h =>
  hS.not_isSmoothMulticurve h.1

/-- A smooth simple closed curve contained in a finite union of pairwise disjoint smooth simple
closed curves is one of them. -/
theorem IsSmoothSimpleClosedCurve.exists_eq_of_subset_iUnion {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hdis : Pairwise (Function.onFun Disjoint c))
    {S : Set F} (hS : IsSmoothSimpleClosedCurve S) (hSC : S ⊆ ⋃ i, c i) : ∃ i, S = c i := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 (hSC hp)
  refine ⟨i, (hc i).eq_of_subset hS ?_⟩
  rw [← connectedComponentIn_iUnion_eq hc hdis hpi]
  exact hS.isConnected.isPreconnected.subset_connectedComponentIn hp hSC

/-- A subset of the surface is a smooth primitive diagram exactly when it is the union of a
finite family of pairwise disjoint smooth simple closed curves, none of which bounds a smooth
disc and no two of which cobound a smooth annulus. -/
theorem isSmoothPrimitiveDiagram_iff_exists_family (C : Set F) :
    IsSmoothPrimitiveDiagram C ↔ ∃ (n : ℕ) (c : Fin n → Set F),
      (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ BoundsSmoothDisk (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧
      (∀ i j, ¬ CoboundSmoothAnnulus (c i) (c j)) ∧ C = ⋃ i, c i := by
  constructor
  · rintro ⟨⟨n, c, hc, hdis, rfl⟩, hann⟩
    exact ⟨n, c, hc, hdis, fun i j => hann _ _ (Set.subset_iUnion c i) (Set.subset_iUnion c j)
      (hc i).1 (hc j).1, rfl⟩
  · rintro ⟨n, c, hc, hdis, hann, rfl⟩
    refine ⟨⟨n, c, hc, hdis, rfl⟩, fun S S' hS hS' hS1 hS1' h => ?_⟩
    obtain ⟨i, rfl⟩ := hS1.exists_eq_of_subset_iUnion (fun i => (hc i).1) hdis hS
    obtain ⟨j, rfl⟩ := hS1'.exists_eq_of_subset_iUnion (fun i => (hc i).1) hdis hS'
    exact hann i j h

/-- The image of a smooth primitive diagram under a diffeomorphism of the surface is a smooth
primitive diagram. -/
theorem IsSmoothPrimitiveDiagram.image {C : Set F} (h : IsSmoothPrimitiveDiagram C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothPrimitiveDiagram (φ '' C) := by
  refine ⟨h.1.image φ, fun S S' hS hS' hS1 hS1' hann => ?_⟩
  have e : ∀ T : Set F, φ '' (φ.symm '' T) = T := fun T => by
    rw [Set.image_image, show (fun x => φ (φ.symm x)) = id from funext φ.apply_symm_apply,
      Set.image_id]
  have hsub : ∀ T : Set F, T ⊆ φ '' C → φ.symm '' T ⊆ C := fun T hT => by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hT hy
    rwa [φ.symm_apply_apply]
  refine h.2 (φ.symm '' S) (φ.symm '' S') (hsub S hS) (hsub S' hS') (hS1.image φ.symm)
    (hS1'.image φ.symm) ?_
  exact CoboundSmoothAnnulus.image hann φ.symm

/-- Smooth isotopy preserves the smooth primitive diagrams. -/
theorem SmoothIsotopic.isSmoothPrimitiveDiagram {C D : Set F} (h : SmoothIsotopic C D)
    (hC : IsSmoothPrimitiveDiagram C) : IsSmoothPrimitiveDiagram D := by
  obtain ⟨φ, rfl⟩ := h.exists_diffeomorph
  exact hC.image φ

end Surface
