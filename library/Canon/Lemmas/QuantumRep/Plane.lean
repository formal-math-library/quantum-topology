/-
The thickened plane inside three-space, and the framed link over the unit circle.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Skein.CircleBand
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Functoriality
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The thickened plane in three-space

Tests of the operator space of a surface need a surface whose thickening maps into `ℝ³` by a
smooth injective orientation-preserving map, and explicit framed links in it.  This file
provides both for the plane and its open subsets, without reference to the operator space.

## Main results

* `QuantumRep.exists_preserves_euclidean`: a smooth injective map of a preconnected oriented
  manifold into `ℝ³` with bijective differentials preserves orientation, or does so after the
  point reflection of `ℝ³`.
* `QuantumRep.exists_embedding_thickened_plane`, `QuantumRep.exists_embedding_thickened_opens`:
  for every orientation of a real plane `V` and every open subset `U` of `V`, the thickening
  `U × ℝ` has a smooth injective orientation-preserving map into `ℝ³`.
* `QuantumRep.exists_framedLink_unitCircle`: an open subset of `ℂ` containing the unit circle
  carries the framed link `S¹ × [-1, 1]` in its thickening.
* `QuantumRep.emptyIndicator_sum_eq_zero`: when `A ^ 4 = -1`, a combination of classes of framed
  links which vanishes in every embedding into `ℝ³` has coefficient zero on the empty link.
* `QuantumRep.exists_units_pow_four_eq_neg_one`: a parameter with `A ^ 4 = -1` exists.
-/

open Set Function Module
open scoped Manifold ContDiff

namespace QuantumRep

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A differentiable map between manifolds of the same dimension that has a differentiable left
inverse has bijective differentials. -/
theorem bijective_mfderiv_of_leftInverse {f : M → M'} {g : M' → M} (hgf : ∀ x, g (f x) = x)
    (hdim : finrank ℝ E = finrank ℝ E') {x : M} (hf : MDifferentiableAt I I' f x)
    (hg : MDifferentiableAt I' I g (f x)) : Bijective (mfderiv I I' f x) := by
  have hcomp : (mfderiv I' I g (f x)).comp (mfderiv I I' f x) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp x hg hf]
    have : g ∘ f = id := funext hgf
    rw [this, mfderiv_id]
    rfl
  have hinj : Injective (mfderiv I I' f x) := by
    intro v w hvw
    have h1 := congrArg (fun u => mfderiv I' I g (f x) u) hvw
    have h2 : ∀ u : E, mfderiv I' I g (f x) (mfderiv I I' f x u) = u := fun u =>
      congrArg (fun L : E →L[ℝ] E => L u) hcomp
    exact (h2 v).symm.trans (h1.trans (h2 w))
  let D : E →L[ℝ] E' := mfderiv I I' f x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : E →ₗ[ℝ] E'))
    hdim).1 hinj⟩

/-- The point reflection `v ↦ -v` of `ℝ³` carries the reversed standard orientation to the
standard one. -/
theorem preserves_neg_euclidean_three :
    (-(Manifold.Orientation.euclidean 3)).Preserves (Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => -v) := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3)))
    (-(_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation))
  have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ
      (M := EuclideanSpace ℝ (Fin 3))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
    have : ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [this, LinearMap.det_smul]
    simp
    norm_num
  rw [_root_.Orientation.map_neg,
    (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 hdet] at h
  have h2 : ∀ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))), - -w = w := fun w => neg_neg w
  rw [h2, ← Manifold.Orientation.neg_ofModel] at h
  exact h

variable [IsManifold I ∞ M]

/-- On a preconnected manifold, a smooth map into `ℝ³` with bijective differentials preserves
the orientation or reverses it. -/
theorem preserves_or_preserves_neg [PreconnectedSpace M] (o : Manifold.Orientation I M)
    {J : M → EuclideanSpace ℝ (Fin 3)} (hJ : ContMDiff I (𝓡 3) ∞ J)
    (hbij : ∀ x, Bijective (mfderiv I (𝓡 3) J x)) :
    o.Preserves (Manifold.Orientation.euclidean 3) J ∨
      o.Preserves (-(Manifold.Orientation.euclidean 3)) J := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact Or.inl fun x => isEmptyElim x
  · have hJ1 : ContMDiffOn I (𝓡 3) 1 J univ := (hJ.of_le (by simp)).contMDiffOn
    rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.euclidean 3)
      (hbij x₀) with h | h
    · exact Or.inl fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hJ1 (fun y _ => hbij y) (mem_univ x₀) h (mem_univ x)
    · exact Or.inr fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ hJ1 (fun y _ => hbij y) (mem_univ x₀) h (mem_univ x)

/-- A smooth injective map of a preconnected oriented manifold into `ℝ³` with bijective
differentials, or its composite with the point reflection of `ℝ³`, preserves orientation. -/
theorem exists_preserves_euclidean [PreconnectedSpace M] (o : Manifold.Orientation I M)
    {J : M → EuclideanSpace ℝ (Fin 3)} (hJ : ContMDiff I (𝓡 3) ∞ J) (hinj : Injective J)
    (hbij : ∀ x, Bijective (mfderiv I (𝓡 3) J x)) :
    ∃ j : M → EuclideanSpace ℝ (Fin 3), ContMDiff I (𝓡 3) ∞ j ∧ Injective j ∧
      o.Preserves (Manifold.Orientation.euclidean 3) j := by
  rcases preserves_or_preserves_neg o hJ hbij with h | h
  · exact ⟨J, hJ, hinj, h⟩
  · have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
      contDiff_neg.contMDiff
    refine ⟨(fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘ J, hneg.comp hJ,
      neg_injective.comp hinj, fun x => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (preserves_neg_euclidean_three (J x)) (h x)
      (hneg.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp))

end General

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The thickening `V × ℝ` of a real plane `V`, with any orientation of `V` and the standard
orientation of the line, has a smooth injective orientation-preserving map into `ℝ³`. -/
theorem exists_embedding_thickened_plane (hV : finrank ℝ V = 2)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) :
    ∃ j : V × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j := by
  have hdim : finrank ℝ (V × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, hV, Module.finrank_self, finrank_euclideanSpace_fin]
  let Λ : (V × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq hdim
  let L₁ : V →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Λ : (V × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (ContinuousLinearMap.inl ℝ V ℝ)
  let L₂ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Λ : (V × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (ContinuousLinearMap.inr ℝ V ℝ)
  have hΛ : ∀ p : V × ℝ, Λ p = L₁ p.1 + L₂ p.2 := by
    intro p
    change Λ p = Λ (p.1, 0) + Λ (0, p.2)
    rw [← map_add]
    simp
  have hJ : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : V × ℝ => Λ p) := by
    have h : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : V × ℝ => L₁ p.1 + L₂ p.2) :=
      (L₁.contMDiff.comp contMDiff_fst).add (L₂.contMDiff.comp contMDiff_snd)
    exact h.congr fun p => hΛ p
  have hK : ContMDiff (𝓡 3) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : EuclideanSpace ℝ (Fin 3) => ((Λ.symm y).1, (Λ.symm y).2)) :=
    (((ContinuousLinearMap.fst ℝ V ℝ).comp
      (Λ.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] V × ℝ)).contMDiff).prodMk
    (((ContinuousLinearMap.snd ℝ V ℝ).comp
      (Λ.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] V × ℝ)).contMDiff)
  have hbij : ∀ p : V × ℝ, Bijective (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun p : V × ℝ => Λ p) p) := fun p =>
    bijective_mfderiv_of_leftInverse (g := fun y => ((Λ.symm y).1, (Λ.symm y).2))
      (fun q => by simp) hdim (hJ.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  exact exists_preserves_euclidean (o.prod Manifold3.realLine) hJ Λ.injective hbij

/-- The thickening `U × ℝ` of an open subset `U` of a real plane, with the restriction of any
orientation of the plane and the standard orientation of the line, has a smooth injective
orientation-preserving map into `ℝ³`. -/
theorem exists_embedding_thickened_opens (hV : finrank ℝ V = 2)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (U : TopologicalSpace.Opens V) :
    ∃ j : U × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        ((o.restrictOpens U).prod Manifold3.realLine).Preserves
          (Manifold.Orientation.euclidean 3) j := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane hV o
  have hι : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : U → V) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : ((o.restrictOpens U).prod Manifold3.realLine).Preserves
      (o.prod Manifold3.realLine) (Prod.map (Subtype.val : U → V) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves U)
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  refine ⟨j ∘ Prod.map (Subtype.val : U → V) (id : ℝ → ℝ), hj.comp hι,
    hinj.comp (Subtype.val_injective.prodMap injective_id), fun q => ?_⟩
  exact (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
    ((hι q).mdifferentiableAt (by simp))

end Plane

section Circle

/-- An open subset of `ℂ` which contains the unit circle carries, in its thickening, the framed
link over the unit circle at height `0` with its vertical framing: the cylinder
`S¹ × [-1, 1]`. -/
theorem exists_framedLink_unitCircle (U : TopologicalSpace.Opens ℂ)
    (hU : Metric.sphere (0 : ℂ) 1 ⊆ U) :
    ∃ K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      Prod.map Subtype.val id '' (K : Set (U × ℝ)) = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, Skein.CircleBand.curve t ∈ U := fun t =>
    hU (by simp [Skein.CircleBand.norm_curve])
  let γ : ℝ → U := fun t => ⟨Skein.CircleBand.curve t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).1
      (contMDiff_iff_contDiff.2 Skein.CircleBand.contDiff_curve)
  have hb : Skein.IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (Skein.CircleBand.periodic_curve t)) (fun _ t h0 => ?_)
      (fun _ t t' h => Skein.CircleBand.curve_eq_imp (congrArg Subtype.val h))
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · apply Skein.CircleBand.mfderiv_curve_ne_zero t
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t := hγ.mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Skein.CircleBand.curve t =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) := mfderiv_comp t h1 h2
      rw [h3, h0]
      exact ContinuousLinearMap.comp_zero _
    · exact (Skein.isInteriorPoint_opens_iff (γ t)).2
        BoundarylessManifold.isInteriorPoint
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ = Metric.sphere (0 : ℂ) 1 := by
    rw [← range_comp]
    change range Skein.CircleBand.curve = _
    rw [Skein.CircleBand.range_curve]
    ext z
    simp
  rw [hr]
  norm_num

end Circle

section Indicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Let `A ^ 4 = -1` and let `M` have a smooth injective orientation-preserving map into `ℝ³`.
If a combination `∑ aᵢ [Lᵢ]` of classes of framed links of `M` vanishes in the skein module of
`ℝ³` under every such map, whatever framed link is put in the complement, then the coefficient
of the empty link in the combination is zero. -/
theorem emptyIndicator_sum_eq_zero [T2Space M] (o : Manifold.Orientation I M) {A : ℂˣ}
    (hA : (A : ℂ) ^ 4 = -1) {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j)
    (hinj : Injective j) (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) {n : ℕ}
    (a : Fin n → ℂ) (L : Fin n → Skein.FramedLink I M)
    (h : ∀ (j' : M → EuclideanSpace ℝ (Fin 3))
      (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (N : Fin n → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ContMDiff I (𝓡 3) ∞ j' → Injective j' →
      o.Preserves (Manifold.Orientation.euclidean 3) j' →
      Disjoint (range j') (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      (∀ i, (N i : Set (EuclideanSpace ℝ (Fin 3))) = j' '' (L i : Set M) ∪ L') →
      ∑ i, a i • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N i) = 0) :
    Skein.SkeinModule.emptyIndicator o ℂ A hA
      (∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i)) = 0 := by
  have h0 := h j ∅ (fun i => (L i).map j) hj hinj ho (by simp) fun i => by
    rw [Skein.FramedLink.coe_map hj hinj ho, Skein.FramedLink.coe_empty, union_empty]
  have h1 := congrArg
    (Skein.SkeinModule.emptyIndicator (Manifold.Orientation.euclidean 3) ℂ A hA) h0
  rw [map_sum, map_zero] at h1
  rw [map_sum, ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Skein.SkeinModule.emptyIndicator_mk,
    Skein.SkeinModule.emptyIndicator_mk, Skein.FramedLink.coe_map hj hinj ho]
  simp only [image_eq_empty]

/-- There is a non-zero complex number `A` with `A ^ 4 = -1`. -/
theorem exists_units_pow_four_eq_neg_one : ∃ A : ℂˣ, (A : ℂ) ^ 4 = -1 := by
  have hz : Complex.exp (Real.pi / 4 * Complex.I) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  exact ⟨Units.mk0 _ (Complex.exp_ne_zero _), hz⟩

end Indicator

end QuantumRep
