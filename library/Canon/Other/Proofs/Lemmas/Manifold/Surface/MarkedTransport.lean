import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov

/-!
# Mapping classes of diffeomorphic marked surfaces

An orientation preserving diffeomorphism that carries one set of marked points onto another
identifies the groups of marked diffeomorphisms and the mapping class groups, by conjugation. The
identification keeps periodic curves, so pseudo-Anosov classes.

## Main definitions

* `Canon.MarkedTransport.markedEquiv`: the conjugation of marked diffeomorphisms;
* `Canon.MarkedTransport.classEquiv`: that of mapping classes.

## Main results

* `Canon.MarkedTransport.isPseudoAnosov_classEquiv`: pseudo-Anosov classes stay so.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I M'} {P : Set M} {P' : Set M'}
  (Θ : M ≃ₘ⟮I, I⟯ M') (hΘ : IsOrientationPreserving o o' Θ) (hP : Θ '' P = P')

include hΘ in
/-- The inverse preserves orientations. -/
theorem isOrientationPreserving_symm : IsOrientationPreserving o' o Θ.symm :=
  hΘ.of_inverse Θ.contMDiff Θ.symm.contMDiff Θ.apply_symm_apply

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
include hP in
/-- The inverse carries the marked points back. -/
theorem symm_image : Θ.symm '' P' = P := by
  rw [← hP, image_image]
  simp

/-- Conjugation by the diffeomorphism. -/
def markedMap (f : markedDiffeomorphismGroup o P) : markedDiffeomorphismGroup o' P' :=
  ⟨(Θ.toHomeomorph.symm.trans (f : M ≃ₜ M)).trans Θ.toHomeomorph,
    ⟨Θ.contMDiff.comp (f.2.1.1.comp Θ.symm.contMDiff),
      Θ.contMDiff.comp (f.2.1.2.comp Θ.symm.contMDiff)⟩,
    hΘ.comp (f.2.2.1.comp (isOrientationPreserving_symm Θ hΘ)
        (f.2.1.1.mdifferentiable (by simp)) (Θ.symm.mdifferentiable (by simp)))
      (Θ.mdifferentiable (by simp))
      ((f.2.1.1.comp Θ.symm.contMDiff).mdifferentiable (by simp)),
    by
      show (fun x => Θ ((f : M ≃ₜ M) (Θ.symm x))) '' P' = P'
      rw [← image_image (g := fun y => Θ y), ← image_image (g := fun y => (f : M ≃ₜ M) y),
        symm_image Θ hP, f.2.2.2, hP]⟩

/-- The value of the conjugate. -/
theorem markedMap_apply (f : markedDiffeomorphismGroup o P) (x : M') :
    ((markedMap Θ hΘ hP f : markedDiffeomorphismGroup o' P') : M' ≃ₜ M') x =
      Θ ((f : M ≃ₜ M) (Θ.symm x)) :=
  rfl

/-- Conjugation of marked diffeomorphisms by the diffeomorphism, an isomorphism. -/
def markedEquiv : markedDiffeomorphismGroup o P ≃* markedDiffeomorphismGroup o' P' where
  toFun := markedMap Θ hΘ hP
  invFun := markedMap Θ.symm (isOrientationPreserving_symm Θ hΘ) (symm_image Θ hP)
  left_inv f := Subtype.ext (Homeomorph.ext fun x => by
    rw [markedMap_apply, markedMap_apply]
    simp)
  right_inv f := Subtype.ext (Homeomorph.ext fun x => by
    rw [markedMap_apply, markedMap_apply]
    simp)
  map_mul' f g := Subtype.ext (Homeomorph.ext fun x => by
    show _ = Θ ((f : M ≃ₜ M) (Θ.symm (Θ ((g : M ≃ₜ M) (Θ.symm x)))))
    rw [markedMap_apply, Θ.symm_apply_apply]
    rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
include hP in
/-- An isotopy to the identity is carried to one. -/
theorem isSmoothlyIsotopicToId_conj {f : M → M} (hf : IsSmoothlyIsotopicToId I P f) :
    IsSmoothlyIsotopicToId I P' (Θ ∘ f ∘ Θ.symm) := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hfix, h0, h1⟩ := hf
  refine ⟨fun p => Θ (F (p.1, Θ.symm p.2)), fun p => Θ (G (p.1, Θ.symm p.2)),
    Θ.contMDiff.comp (hF.comp (contMDiff_fst.prodMk (Θ.symm.contMDiff.comp contMDiff_snd))),
    Θ.contMDiff.comp (hG.comp (contMDiff_fst.prodMk (Θ.symm.contMDiff.comp contMDiff_snd))),
    fun t x => ?_, fun t x => ?_, fun t x hx => ?_, fun x => ?_, fun x => ?_⟩
  · simp [hGF]
  · simp [hFG]
  · have : Θ.symm x ∈ P := symm_image Θ hP ▸ mem_image_of_mem Θ.symm hx
    simp [hfix t _ this]
  · simp [h0]
  · simp [h1]

/-- Conjugation of mapping classes by the diffeomorphism, an isomorphism. -/
def classEquiv : MappingClassGroup o P ≃* MappingClassGroup o' P' :=
  QuotientGroup.congr _ _ (markedEquiv Θ hΘ hP) (by
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨f, hf, rfl⟩
      exact isSmoothlyIsotopicToId_conj Θ hP hf
    · refine ⟨(markedEquiv Θ hΘ hP).symm f, ?_, (markedEquiv Θ hΘ hP).apply_symm_apply f⟩
      exact isSmoothlyIsotopicToId_conj Θ.symm (symm_image Θ hP) hf)

/-- The class of a diffeomorphism goes to that of the conjugate. -/
@[simp]
theorem classEquiv_mk (f : markedDiffeomorphismGroup o P) :
    classEquiv Θ hΘ hP (MappingClassGroup.mk o P f) =
      MappingClassGroup.mk o' P' (markedEquiv Θ hΘ hP f) :=
  rfl

/-- The image of a curve. -/
def mapCurve (c : SimpleClosedCurve I M) : SimpleClosedCurve I M' where
  toFun := Θ ∘ c.toFun
  contMDiff_toFun := Θ.contMDiff.comp c.contMDiff_toFun
  periodic t := congrArg Θ (c.periodic t)
  injective_mod s t h := c.injective_mod s t (Θ.injective h)
  immersion t h := c.immersion t (by
    have hc := mfderiv_comp t (Θ.symm.mdifferentiable (by simp) (Θ (c t)))
      ((Θ.contMDiff.comp c.contMDiff_toFun).mdifferentiable (by simp) t)
    rw [show (⇑Θ.symm ∘ (⇑Θ ∘ c.toFun)) = c.toFun from
      funext fun x => Θ.symm_apply_apply (c x)] at hc
    rw [hc]
    exact (congrArg (mfderiv I I Θ.symm (Θ (c t))) h).trans (ContinuousLinearMap.map_zero _))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- The points of the image of a curve. -/
theorem range_mapCurve (c : SimpleClosedCurve I M) : (mapCurve Θ c).range = Θ '' c.range :=
  range_comp Θ c.toFun

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
include hP in
/-- An essential curve goes to one. -/
theorem isEssentialRel_mapCurve {c : SimpleClosedCurve I M} (hc : c.IsEssentialRel P) :
    (mapCurve Θ c).IsEssentialRel P' := by
  obtain ⟨h₁, h₂, h₃⟩ := hc
  have hb : Θ '' I.boundary M = I.boundary M' := Θ.image_boundary (by simp)
  have hs : ∀ s : Set M, Θ.symm '' (Θ '' s) = s := fun s => by simp [image_image]
  refine ⟨?_, fun f hf hfd => ?_, fun f hf hf₀ hf₁ => ?_⟩
  · rw [range_mapCurve, ← hP, ← hb, ← image_union]
    exact (disjoint_image_iff Θ.injective).2 h₁
  · have h := h₂ (Θ.symm ∘ f) (Θ.symm.toHomeomorph.isEmbedding.comp hf)
      (by rw [image_comp, hfd, range_mapCurve, hs])
    contrapose! h
    rw [range_comp, ← symm_image Θ hP, ← image_inter (f := ⇑Θ.symm) Θ.symm.injective]
    exact h.image _
  · have h := h₃ (Θ.symm ∘ f) (Θ.symm.toHomeomorph.isEmbedding.comp hf)
      (by rw [image_comp, hf₀, range_mapCurve, hs])
      (by
        rw [image_comp]
        refine (image_mono hf₁).trans ?_
        conv_lhs => rw [← hb, hs])
    contrapose! h
    rw [range_comp, ← symm_image Θ hP]
    exact (disjoint_image_iff Θ.symm.injective).2 h

/-- A periodic curve goes to one. -/
theorem hasPeriodicCurve_classEquiv {φ : MappingClassGroup o P} (h : HasPeriodicCurve φ) :
    HasPeriodicCurve (classEquiv Θ hΘ hP φ) := by
  obtain ⟨m, hm, f, hf, c, d, hc, hd, Φ, hΦ, hdisj, h0, h1⟩ := h
  refine ⟨m, hm, markedEquiv Θ hΘ hP f, by rw [← classEquiv_mk, hf, map_pow], mapCurve Θ c,
    mapCurve Θ d, isEssentialRel_mapCurve Θ hP hc, ?_, fun s => mapCurve Θ (Φ s),
    Θ.contMDiff.comp hΦ, fun s => ?_, congrArg (Θ ∘ ·) h0, ?_⟩
  · rw [range_mapCurve, range_mapCurve, hd, image_image, image_image]
    refine image_congr fun x _ => ?_
    show _ = Θ ((f : M ≃ₜ M) (Θ.symm (Θ x)))
    rw [Θ.symm_apply_apply]
  · rw [range_mapCurve, ← hP]
    exact (disjoint_image_iff Θ.injective).2 (hdisj s)
  · rw [range_mapCurve, range_mapCurve, h1]

include hP in
/-- Pseudo-Anosov classes go to pseudo-Anosov classes. -/
theorem isPseudoAnosov_classEquiv {φ : MappingClassGroup o P} (h : IsPseudoAnosov φ) :
    IsPseudoAnosov (classEquiv Θ hΘ hP φ) := by
  obtain ⟨⟨hc, ht, hn, hd, hfin, hdisj⟩, hord, hper⟩ := h
  refine ⟨⟨Θ.toHomeomorph.compactSpace, Θ.toHomeomorph.t2Space,
    Θ.toHomeomorph.surjective.connectedSpace Θ.continuous, hd, hP ▸ hfin.image Θ, ?_⟩,
    fun ho => hord ?_, fun hp => hper ?_⟩
  · rw [← hP, ← Θ.image_boundary (by simp)]
    exact (disjoint_image_iff Θ.injective).2 hdisj
  · exact ((classEquiv Θ hΘ hP).injective.isOfFinOrder_iff
      (f := (classEquiv Θ hΘ hP).toMonoidHom)).1 ho
  · obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o P φ
    have := hasPeriodicCurve_classEquiv Θ.symm (isOrientationPreserving_symm Θ hΘ)
      (symm_image Θ hP) hp
    rw [classEquiv_mk, classEquiv_mk] at this
    convert this
    exact ((markedEquiv Θ hΘ hP).symm_apply_apply f).symm

end Canon.MarkedTransport

end
