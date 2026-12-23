/-
Tangent data split by coframes which are carried by embeddings of open sets.
-/
import Canon.Lemmas.Manifold.Pontryagin.Coframe
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Data split by the coframes of two embedded open sets

Coframes on two open sets which are embedded in a closed manifold and agree along a transition
give, near any closed subset of the union, data whose injection is the coframe followed by the
first inclusion and whose left inverse is the first projection followed by its inverse.  For such
data the projection, and the mixed composites along a map which carries one coframe to another,
are the same at all these points.

## Main definitions

* `Manifold.TangentData.IsSplitAt`: data split by a coframe at a point.

## Main results

* `Manifold.exists_pushforward_coframeOn`: coframes go along embeddings of open sets.
* `Manifold.exists_tangentData_isSplitAt_two`: data split by two coframes.
* `Manifold.TangentData.IsSplitAt.composites_eq`: the mixed composites.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function TopologicalSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The coframe carried by an embedding of an open set.**  An invertible smooth coframe on an
open set goes to one on its image under an injective local diffeomorphism. -/
theorem exists_pushforward_coframeOn [CompleteSpace E] {h : N → M} {V : Set N} (hV : IsOpen V)
    (hh : ∀ p ∈ V, IsLocalDiffeomorphAt J I ∞ h p) (hinj : InjOn h V) {Θ : N → E' →L[ℝ] P}
    (hΘ : ∀ p ∈ V, IsSmoothCoframeAt J Θ p) (hΘi : ∀ p ∈ V, (Θ p).IsInvertible) :
    ∃ Φ : M → E →L[ℝ] P, (∀ x ∈ h '' V, IsSmoothCoframeAt I Φ x ∧
        IsSmoothFrameAt I (fun y => (Φ y).inverse) x ∧ (Φ x).IsInvertible) ∧
      ∀ p ∈ V, (Φ (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) = Θ p ∧
        (Φ (h p)).inverse = (show E' →L[ℝ] E from mfderiv J I h p).comp (Θ p).inverse := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, fun x hx => absurd hx (by simp), fun p hp => absurd hp (notMem_empty p)⟩
  let U : Opens N := ⟨V, hV⟩
  have : Nonempty U := ⟨⟨p₀, hp₀⟩⟩
  let v : U → N := Subtype.val
  have hv : IsLocalDiffeomorph J J ∞ v := isLocalDiffeomorph_subtype_val U
  have hd : ∀ q : U, (show E' →L[ℝ] E' from mfderiv J J v q) = ContinuousLinearMap.id ℝ E' :=
    fun q => mfderiv_opens_subtype_val U q
  obtain ⟨Φ, hΦ, hΦh⟩ := exists_pushforward_coframe (J := J) (I := I) (h := h ∘ v)
    (Θ := fun q => Θ q.1) (fun q => (hv q).comp I M (hh _ q.2))
    (fun q r e => Subtype.ext (hinj q.2 r.2 e)) (fun q => by
      refine ((hΘ _ q.2).comp_mfderiv (g := v) (hv q).contMDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_)
      show (Θ r.1).comp _ = ((Θ r.1).comp (show E' →L[ℝ] E' from mfderiv J J v r)).comp _
      rw [hd, ContinuousLinearMap.comp_id]) fun q => hΘi _ q.2
  refine ⟨Φ, fun x hx => hΦ x ?_, fun p hp => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨⟨p, hp⟩, rfl⟩
  · have he : (show E' →L[ℝ] E from mfderiv J I (h ∘ v) ⟨p, hp⟩) =
        (show E' →L[ℝ] E from mfderiv J I h p) := by
      have h1 := mfderiv_comp (⟨p, hp⟩ : U) ((hh p hp).mdifferentiableAt (by simp))
        ((hv ⟨p, hp⟩).mdifferentiableAt (by simp))
      exact h1.trans (by rw [mfderiv_opens_subtype_val]; rfl)
    have h2 := hΦh ⟨p, hp⟩
    rwa [he] at h2

namespace TangentData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data are **split by the coframe** `Θ`, carried by `h`, at `p`: at `h p` the injection is
the coframe followed by the first inclusion, and the left inverse the first projection followed
by the inverse of the coframe. -/
def IsSplitAt (D : TangentData I M (P × F)) (h : N → M) (Θ : N → E' →L[ℝ] P) (p : N) : Prop :=
  (D.incl (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) =
      (ContinuousLinearMap.inl ℝ P F).comp (Θ p) ∧
    D.proj (h p) = (show E' →L[ℝ] E from mfderiv J I h p).comp
      ((Θ p).inverse.comp (ContinuousLinearMap.fst ℝ P F))

variable {D : TangentData I M (P × F)} {h : N → M} {Θ : N → E' →L[ℝ] P}

omit [IsManifold J ∞ N] in
/-- Data split at all points of a set are constant in the coframe there. -/
theorem isConstantIn_of_isSplitAt {S : Set N}
    (hS : ∀ p ∈ S, D.IsSplitAt (J := J) h Θ p) : D.IsConstantIn (J := J) h Θ S :=
  ⟨ContinuousLinearMap.inl ℝ P F, ContinuousLinearMap.fst ℝ P F, hS⟩

omit [IsManifold J ∞ N] in
/-- The projection of split data is the product of the first projection and inclusion. -/
theorem IsSplitAt.projector_eq {p : N} (hp : D.IsSplitAt (J := J) h Θ p)
    (hΘ : (Θ p).IsInvertible) :
    D.projector (h p) =
      (ContinuousLinearMap.inl ℝ P F).comp (ContinuousLinearMap.fst ℝ P F) := by
  refine ContinuousLinearMap.ext fun w => ?_
  show D.incl (h p) (D.proj (h p) w) = _
  rw [hp.2]
  exact (DFunLike.congr_fun hp.1 _).trans
    (congrArg (ContinuousLinearMap.inl ℝ P F) (hΘ.self_apply_inverse _))

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J ∞ N']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {D' : TangentData I M' (P × F')}
  {h' : N' → M'} {Θ' : N' → E' →L[ℝ] P}

omit [IsManifold J ∞ N] [IsManifold J ∞ N'] in
/-- **The mixed composites along a map which carries one coframe to the other.** -/
theorem IsSplitAt.composites_eq {f : M → M'} {k : N → N'} {p : N}
    (hp : D.IsSplitAt (J := J) h Θ p) (hp' : D'.IsSplitAt (J := J) h' Θ' (k p))
    (hf : IsLocalDiffeomorphAt I I ∞ f (h p)) (hh : MDifferentiableAt J I h p)
    (hh' : MDifferentiableAt J I h' (k p)) (hk : MDifferentiableAt J J k p)
    (he : h' ∘ k =ᶠ[𝓝 p] f ∘ h) (hΘ : (Θ p).IsInvertible) (hΘ' : (Θ' (k p)).IsInvertible)
    (hrel : (Θ' (k p)).comp (show E' →L[ℝ] E' from mfderiv J J k p) = Θ p) :
    (D.incl (h p)).comp
        ((show E →L[ℝ] E from mfderiv I I f (h p)).inverse.comp (D'.proj (f (h p)))) =
      (ContinuousLinearMap.inl ℝ P F).comp (ContinuousLinearMap.fst ℝ P F') ∧
    (D'.incl (f (h p))).comp
        ((show E →L[ℝ] E from mfderiv I I f (h p)).comp (D.proj (h p))) =
      (ContinuousLinearMap.inl ℝ P F').comp (ContinuousLinearMap.fst ℝ P F) := by
  have hd : ∀ u, (show E' →L[ℝ] E from mfderiv J I h' (k p))
      ((show E' →L[ℝ] E' from mfderiv J J k p) u) =
      (show E →L[ℝ] E from mfderiv I I f (h p)) ((show E' →L[ℝ] E from mfderiv J I h p) u) := by
    intro u
    have h1 := (mfderiv_comp p hh' hk).symm.trans
      (he.mfderiv_eq.trans (mfderiv_comp p (hf.mdifferentiableAt (by simp)) hh))
    exact DFunLike.congr_fun h1 u
  have hval : f (h p) = h' (k p) := he.self_of_nhds.symm
  have hΘk : ∀ v, (show E' →L[ℝ] E' from mfderiv J J k p) ((Θ p).inverse v) =
      (Θ' (k p)).inverse v := fun v => by
    refine hΘ'.bijective.1 ?_
    rw [hΘ'.self_apply_inverse]
    exact (DFunLike.congr_fun hrel _).trans (hΘ.self_apply_inverse v)
  refine ⟨ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · show D.incl (h p) ((show E →L[ℝ] E from mfderiv I I f (h p)).inverse
      (D'.proj (f (h p)) w)) = _
    rw [hval, hp'.2]
    show D.incl (h p) ((show E →L[ℝ] E from mfderiv I I f (h p)).inverse
      ((show E' →L[ℝ] E from mfderiv J I h' (k p)) ((Θ' (k p)).inverse w.1))) = _
    rw [← hΘk, hd, (isInvertible_mfderiv hf).inverse_apply_self]
    exact (DFunLike.congr_fun hp.1 _).trans
      (congrArg (ContinuousLinearMap.inl ℝ P F) (hΘ.self_apply_inverse _))
  · show D'.incl (f (h p)) ((show E →L[ℝ] E from mfderiv I I f (h p)) (D.proj (h p) w)) = _
    rw [hp.2]
    show D'.incl (f (h p)) ((show E →L[ℝ] E from mfderiv I I f (h p))
      ((show E' →L[ℝ] E from mfderiv J I h p) ((Θ p).inverse w.1))) = _
    rw [← hd, hΘk, hval]
    exact (DFunLike.congr_fun hp'.1 _).trans
      (congrArg (ContinuousLinearMap.inl ℝ P F') (hΘ'.self_apply_inverse _))

end TangentData

variable {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H' N₂] [IsManifold J ∞ N₂]
  [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Data split by two coframes.**  Invertible smooth coframes on two embedded open sets which
agree along transitions split suitable data near any closed subset of the union of the images. -/
theorem exists_tangentData_isSplitAt_two [CompleteSpace E'] {h₁ : N → M} {V₁ : Set N}
    (hV₁ : IsOpen V₁) (hh₁ : ∀ p ∈ V₁, IsLocalDiffeomorphAt J I ∞ h₁ p) (hinj₁ : InjOn h₁ V₁)
    {Θ₁ : N → E' →L[ℝ] P} (hΘ₁ : ∀ p ∈ V₁, IsSmoothCoframeAt J Θ₁ p)
    (hΘi₁ : ∀ p ∈ V₁, (Θ₁ p).IsInvertible) {h₂ : N₂ → M} {V₂ : Set N₂} (hV₂ : IsOpen V₂)
    (hh₂ : ∀ p ∈ V₂, IsLocalDiffeomorphAt J I ∞ h₂ p) (hinj₂ : InjOn h₂ V₂)
    {Θ₂ : N₂ → E' →L[ℝ] P} (hΘ₂ : ∀ p ∈ V₂, IsSmoothCoframeAt J Θ₂ p)
    (hΘi₂ : ∀ p ∈ V₂, (Θ₂ p).IsInvertible)
    (hov : ∀ p ∈ V₁, h₁ p ∈ h₂ '' V₂ → ∃ k : N → N₂, k p ∈ V₂ ∧ h₂ ∘ k =ᶠ[𝓝 p] h₁ ∧
      MDifferentiableAt J J k p ∧
      (Θ₂ (k p)).comp (show E' →L[ℝ] E' from mfderiv J J k p) = Θ₁ p)
    {C : Set M} (hC : IsClosed C) (hCh : C ⊆ h₁ '' V₁ ∪ h₂ '' V₂) :
    ∃ (n : ℕ) (D : TangentData I M (P × (Fin n → E))) (W : Set M), IsOpen W ∧ C ⊆ W ∧
      (∀ p ∈ V₁, h₁ p ∈ W → D.IsSplitAt (J := J) h₁ Θ₁ p) ∧
      ∀ p ∈ V₂, h₂ p ∈ W → D.IsSplitAt (J := J) h₂ Θ₂ p := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ₁, hΦ₁, hΦh₁⟩ := exists_pushforward_coframeOn (I := I) hV₁ hh₁ hinj₁ hΘ₁ hΘi₁
  obtain ⟨Φ₂, hΦ₂, hΦh₂⟩ := exists_pushforward_coframeOn (I := I) hV₂ hh₂ hinj₂ hΘ₂ hΘi₂
  have hopen₁ : IsOpen (h₁ '' V₁) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Ψ, hpΨ, hΨ⟩ := hh₁ p hp
    have he : map h₁ (𝓝 p) = 𝓝 (h₁ p) := by
      rw [map_congr (eventuallyEq_of_mem (Ψ.open_source.mem_nhds hpΨ) hΨ), hΨ hpΨ]
      exact Ψ.toOpenPartialHomeomorph.map_nhds_eq hpΨ
    rw [← he]
    exact image_mem_map (hV₁.mem_nhds hp))
  have hopen₂ : IsOpen (h₂ '' V₂) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Ψ, hpΨ, hΨ⟩ := hh₂ p hp
    have he : map h₂ (𝓝 p) = 𝓝 (h₂ p) := by
      rw [map_congr (eventuallyEq_of_mem (Ψ.open_source.mem_nhds hpΨ) hΨ), hΨ hpΨ]
      exact Ψ.toOpenPartialHomeomorph.map_nhds_eq hpΨ
    rw [← he]
    exact image_mem_map (hV₂.mem_nhds hp))
  set Φ : M → E →L[ℝ] P := (h₁ '' V₁).piecewise Φ₁ Φ₂
  have hagree : ∀ x ∈ h₂ '' V₂, Φ x = Φ₂ x := fun x hx => by
    by_cases h : x ∈ h₁ '' V₁
    swap
    · exact piecewise_eq_of_notMem _ _ _ h
    rw [show Φ x = Φ₁ x from piecewise_eq_of_mem _ _ _ h]
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨k, hk, he, hkd, hrel⟩ := hov p hp hx
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨v, rfl⟩ := (isInvertible_mfderiv (hh₁ p hp)).bijective.2 u
    have h1 := DFunLike.congr_fun (hΦh₁ p hp).1 v
    have h2 := DFunLike.congr_fun (hΦh₂ _ hk).1 ((show E' →L[ℝ] E' from mfderiv J J k p) v)
    refine h1.trans ((DFunLike.congr_fun hrel v).symm.trans (h2.symm.trans ?_))
    show Φ₂ (h₂ (k p)) _ = Φ₂ (h₁ p) _
    rw [show h₂ (k p) = h₁ p from he.self_of_nhds]
    refine congrArg (Φ₂ (h₁ p)) ?_
    have h3 := (mfderiv_comp p ((hh₂ _ hk).mdifferentiableAt (by simp)) hkd).symm.trans
      he.mfderiv_eq
    exact DFunLike.congr_fun h3 v
  have hΦ : ∀ x ∈ h₁ '' V₁ ∪ h₂ '' V₂, IsSmoothCoframeAt I Φ x ∧
      IsSmoothFrameAt I (fun y => (Φ y).inverse) x ∧ (Φ x).IsInvertible := by
    rintro x (hx | hx)
    · obtain ⟨ha, hb, hc⟩ := hΦ₁ x hx
      have hev : Φ =ᶠ[𝓝 x] Φ₁ := eventually_of_mem (hopen₁.mem_nhds hx) fun y hy =>
        piecewise_eq_of_mem _ _ _ hy
      refine ⟨ha.congr_of_eventuallyEq (hev.mono fun y hy => by simp only [hy]),
        hb.congr_of_eventuallyEq (hev.mono fun y hy => by simp only [hy]), hev.self_of_nhds ▸ hc⟩
    · obtain ⟨ha, hb, hc⟩ := hΦ₂ x hx
      have hev : Φ =ᶠ[𝓝 x] Φ₂ := eventually_of_mem (hopen₂.mem_nhds hx) hagree
      refine ⟨ha.congr_of_eventuallyEq (hev.mono fun y hy => by simp only [hy]),
        hb.congr_of_eventuallyEq (hev.mono fun y hy => by simp only [hy]), hev.self_of_nhds ▸ hc⟩
  obtain ⟨n, D, hD⟩ := exists_tangentData_eq_of_isClosed (I := I) (V := P)
    (hopen₁.union hopen₂) hC hCh (Φ := Φ) (Ψ := fun x => (Φ x).inverse)
    (fun x hx => (hΦ x hx).1) (fun x hx => (hΦ x hx).2.1)
    fun x hx v => (hΦ x hx).2.2.inverse_apply_self v
  obtain ⟨W, hW, hCW, hWD⟩ := eventually_nhdsSet_iff_exists.1 hD
  refine ⟨n, D, W, hW, hCW, fun p hp hpW => ⟨?_, ?_⟩, fun p hp hpW => ⟨?_, ?_⟩⟩
  · rw [(hWD _ hpW).1, show Φ (h₁ p) = Φ₁ (h₁ p) from
      piecewise_eq_of_mem _ _ _ (mem_image_of_mem h₁ hp), ContinuousLinearMap.comp_assoc,
      (hΦh₁ p hp).1]
  · rw [(hWD _ hpW).2, show Φ (h₁ p) = Φ₁ (h₁ p) from
      piecewise_eq_of_mem _ _ _ (mem_image_of_mem h₁ hp), (hΦh₁ p hp).2]
    rfl
  · rw [(hWD _ hpW).1, hagree _ (mem_image_of_mem h₂ hp), ContinuousLinearMap.comp_assoc,
      (hΦh₂ p hp).1]
  · rw [(hWD _ hpW).2, hagree _ (mem_image_of_mem h₂ hp), (hΦh₂ p hp).2]
    rfl

end Manifold

end
