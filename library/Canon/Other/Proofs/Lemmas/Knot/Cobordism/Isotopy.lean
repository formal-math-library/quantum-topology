import Canon.Other.Proofs.Lemmas.Knot.Cobordism.EndFixed
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isotopy of cobordisms relative to the boundary

It is an equivalence relation, and a diffeomorphism of space-time fixing both ends pointwise and
preserving the slab carries a cobordism to a cobordism between the same links.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {S S' S'' : LinkCobordism L₀ L₁}

theorem contDiff_apply_one {F : ℝ → SpaceTime ≃ SpaceTime}
    (h : ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2)) :
    ContDiff ℝ ∞ (F 1) :=
  h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : SpaceTime => ((1 : ℝ), p))

theorem contDiff_symm_apply_one {F : ℝ → SpaceTime ≃ SpaceTime}
    (h : ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2)) : ContDiff ℝ ∞ (F 1).symm :=
  h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : SpaceTime => ((1 : ℝ), p))

/-- Every cobordism is isotopic to itself. -/
theorem IsIsotopicRelBoundary.refl (S : LinkCobordism L₀ L₁) : S.IsIsotopicRelBoundary S :=
  ⟨fun _ => Equiv.refl SpaceTime, contDiff_snd, contDiff_snd, rfl, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ => Iff.rfl, by simp, fun p u v h => by simpa using h⟩

/-- Isotopy relative to the boundary is symmetric. -/
theorem IsIsotopicRelBoundary.symm (h : S.IsIsotopicRelBoundary S') :
    S'.IsIsotopicRelBoundary S := by
  obtain ⟨F, hF, hG, h0, hends, hslab, himg, hpos⟩ := h
  have d := (contDiff_apply_one hF).differentiable (by simp)
  have d' := (contDiff_symm_apply_one hG).differentiable (by simp)
  refine ⟨fun s => (F s).symm, hG, by simpa using hF, by simp [h0], fun s x => ?_,
    fun s p => by rw [← hslab s ((F s).symm p), Equiv.apply_symm_apply],
    by rw [← himg]; simp [← Set.image_comp], fun p u v h => ?_⟩
  · exact ⟨(F s).symm_apply_eq.2 (hends s x).1.symm, (F s).symm_apply_eq.2 (hends s x).2.symm⟩
  obtain ⟨q, hq, rfl⟩ : p ∈ F 1 '' S.carrier := himg ▸ mem_carrier_of_isPositiveFrame S' h
  have hmaps : MapsTo (F 1).symm S'.carrier S.carrier := by
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := himg.symm.subset hx
    simpa using hy
  have hspan : ∀ z ∈ tangentSpan S'.carrier (F 1 q),
      fderiv ℝ (F 1).symm (F 1 q) z ∈ tangentSpan S.carrier q := fun z hz => by
    simpa [tangentSpan] using tangentSpan_le_comap (d' (F 1 q)).hasFDerivAt.hasFDerivWithinAt
      hmaps hz
  have hindep : LinearIndependent ℝ
      ![fderiv ℝ (F 1).symm (F 1 q) u, fderiv ℝ (F 1).symm (F 1 q) v] := by
    have h' := linearIndependent_of_isPositiveFrame S' h
    rw [LinearIndependent.pair_iff] at h' ⊢
    intro a b hab
    refine h' a b ?_
    have := congrArg (fderiv ℝ (F 1) ((F 1).symm (F 1 q))) hab
    simpa [map_add, map_smul, EndFixed.fderiv_apply_fderiv_symm d d'] using this
  obtain ⟨hu, hv⟩ := mem_tangentSpan_of_isPositiveFrame S' h
  simp only [Equiv.symm_apply_apply]
  refine (S.isPositiveFrame_or_swap hq (hspan u hu) (hspan v hv) hindep).resolve_right fun hsw => ?_
  have h2 := hpos _ _ _ hsw
  rw [EndFixed.fderiv_apply_fderiv_symm d d', EndFixed.fderiv_apply_fderiv_symm d d'] at h2
  exact not_isPositiveFrame_swap S' h h2

/-- Isotopy relative to the boundary is transitive. -/
theorem IsIsotopicRelBoundary.trans (h : S.IsIsotopicRelBoundary S')
    (h' : S'.IsIsotopicRelBoundary S'') : S.IsIsotopicRelBoundary S'' := by
  obtain ⟨F, hF, hG, h0, hends, hslab, himg, hpos⟩ := h
  obtain ⟨F', hF', hG', h0', hends', hslab', himg', hpos'⟩ := h'
  refine ⟨fun s => (F s).trans (F' s), hF'.comp (contDiff_fst.prodMk hF),
    hG.comp (contDiff_fst.prodMk hG'), by simp [h0, h0'], fun s x => ?_,
    fun s p => (hslab' s _).trans (hslab s p), ?_, fun p u v h => ?_⟩
  · simp [(hends s x).1, (hends s x).2, (hends' s x).1, (hends' s x).2]
  · rw [Equiv.coe_trans, Set.image_comp, himg, himg']
  · rw [Equiv.coe_trans, fderiv_comp p ((contDiff_apply_one hF').differentiable (by simp) _)
      ((contDiff_apply_one hF).differentiable (by simp) _)]
    exact hpos' _ _ _ (hpos p u v h)

theorem mem_tangentSpan_image_iff {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) {A : Set SpaceTime} {q u : SpaceTime} :
    u ∈ tangentSpan (e '' A) q ↔ fderiv ℝ e.symm q u ∈ tangentSpan A (e.symm q) := by
  constructor <;> intro h
  · have := tangentSpan_le_comap (T := A) (he' q).hasFDerivAt.hasFDerivWithinAt
      (by rintro _ ⟨y, hy, rfl⟩; simpa using hy) h
    simpa [tangentSpan] using this
  · have := tangentSpan_le_comap (he (e.symm q)).hasFDerivAt.hasFDerivWithinAt
      (mapsTo_image e A) h
    simpa [tangentSpan, EndFixed.fderiv_fderiv_symm he he'] using this

/-- A diffeomorphism fixing an end pointwise and preserving the slab keeps the oriented slice
there. -/
theorem isOrientedSlice_image {A : Set SpaceTime} {pos : SpaceTime → SpaceTime → SpaceTime → Prop}
    {e : SpaceTime ≃ SpaceTime} {t : ℝ} {L : Link}
    (h : IsOrientedSlice A pos t L) (ht : t = 0 ∨ t = 1) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (hfix : ∀ x, e (x, t) = (x, t))
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) :
    IsOrientedSlice (e '' A) (fun q u v =>
      pos (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v)) t L := by
  have hd := he.differentiable (by simp)
  have hd' := he'.differentiable (by simp)
  have hfix' : ∀ x, e.symm (x, t) = (x, t) := fun x => e.symm_apply_eq.2 (hfix x).symm
  refine ⟨?_, fun i s => ?_⟩
  · rw [← h.1]
    ext x
    simp [mem_image_equiv, hfix']
  · obtain ⟨w, hw, hpos⟩ := h.2 i s
    refine ⟨fderiv ℝ e (L.curve i s, t) w, EndFixed.fderiv_rising hd hd' hslab ht hfix _ hw, ?_⟩
    have h1 := EndFixed.fderiv_symm_fderiv hd hd' (L.curve i s, t) w
    rw [hfix] at h1
    simpa only [hfix', h1, EndFixed.fderiv_horizontal (hd' _) hfix'] using hpos

/-- The image of a cobordism under a diffeomorphism of space-time that preserves the slab, between
links that are its oriented slices at the two ends. -/
def pushforward (S : LinkCobordism L₀ L₁) (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm) (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1)
    {K₀ K₁ : Link}
    (h₀ : IsOrientedSlice (e '' S.carrier) (fun q u v =>
      S.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v)) 0 K₀)
    (h₁ : IsOrientedSlice (e '' S.carrier) (fun q u v =>
      S.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v)) 1 K₁) :
    LinkCobordism K₀ K₁ where
  carrier := e '' S.carrier
  IsPositiveFrame q u v :=
    S.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v)
  isCompact := S.isCompact.image he.continuous
  exists_chart := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨φ, hpφ, hs, hs', hsl, hmem⟩ := S.exists_chart p hp
    let h : SpaceTime ≃ₜ SpaceTime := ⟨e.symm, he'.continuous, he.continuous⟩
    refine ⟨h.toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, by simpa [h] using hpφ⟩,
      hs.comp he'.contDiffOn fun x hx => hx.2, he.comp_contDiffOn (hs'.mono fun y hy => hy.1),
      fun x hx => ?_, fun x hx => ?_⟩
    · rw [← Equiv.apply_symm_apply e x, hslab]
      simpa [h] using hsl _ hx.2
    · rw [mem_image_equiv]
      exact hmem _ hx.2
  exists_form := by
    obtain ⟨form, hc, halt, hnd, hiff⟩ := S.exists_form
    have hd := he.differentiable (by simp)
    have hd' := he'.differentiable (by simp)
    refine ⟨fun q => (form (e.symm q)).bilinearComp (fderiv ℝ e.symm q) (fderiv ℝ e.symm q),
      ?_, ?_, ?_, fun q u v => ?_⟩
    · have hD : Continuous (fderiv ℝ e.symm) := he'.continuous_fderiv (by simp)
      have hc' : ContinuousOn (fun q => form (e.symm q)) (e '' S.carrier) :=
        hc.comp he'.continuous.continuousOn (by rintro _ ⟨y, hy, rfl⟩; simpa using hy)
      refine continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun v => ?_
      simp only [ContinuousLinearMap.bilinearComp_apply]
      exact (hc'.clm_apply (hD.clm_apply continuous_const).continuousOn).clm_apply
        (hD.clm_apply continuous_const).continuousOn
    · rintro _ ⟨p, hp, rfl⟩ u
      simpa using halt p hp _
    · rintro _ ⟨p, hp, rfl⟩ u hu v hv hli
      rw [mem_tangentSpan_image_iff hd hd'] at hu hv
      simp only [Equiv.symm_apply_apply, ContinuousLinearMap.bilinearComp_apply] at hu hv ⊢
      refine hnd p hp _ hu _ hv ?_
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      refine hli a b ?_
      have := congrArg (fderiv ℝ e (e.symm (e p))) hab
      simpa [map_add, map_smul, EndFixed.fderiv_apply_fderiv_symm hd hd'] using this
    · rw [hiff, mem_tangentSpan_image_iff hd hd', mem_tangentSpan_image_iff hd hd',
        mem_image_equiv]
      rfl
  slice_zero := h₀
  slice_one := h₁

/-- The image of a cobordism under a diffeomorphism of space-time that fixes both ends pointwise
and preserves the slab. -/
def map (S : LinkCobordism L₀ L₁) (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm)
    (hends : ∀ x, e (x, 0) = (x, 0) ∧ e (x, 1) = (x, 1))
    (hslab : ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) : LinkCobordism L₀ L₁ :=
  S.pushforward e he he' hslab
    (isOrientedSlice_image S.slice_zero (Or.inl rfl) he he' (fun x => (hends x).1) hslab)
    (isOrientedSlice_image S.slice_one (Or.inr rfl) he he' (fun x => (hends x).2) hslab)

/-- An isotopy of space-time relative to the ends carries a cobordism to an isotopic one. -/
theorem isIsotopicRelBoundary_map (S : LinkCobordism L₀ L₁) (F : ℝ → SpaceTime ≃ SpaceTime)
    (hF : ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2))
    (hG : ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2))
    (h0 : F 0 = Equiv.refl SpaceTime)
    (hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1))
    (hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) :
    S.IsIsotopicRelBoundary (S.map (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hG)
      (hends 1) (hslab 1)) := by
  refine ⟨F, hF, hG, h0, hends, hslab, rfl, fun p u v h => ?_⟩
  simp only [map, pushforward, Equiv.symm_apply_apply, EndFixed.fderiv_symm_fderiv
    ((contDiff_apply_one hF).differentiable (by simp))
    ((contDiff_symm_apply_one hG).differentiable (by simp))]
  exact h

end Canon.LinkCobordism
