/-
Tangent data pulled back along local diffeomorphisms, carried along embeddings, and glued.
-/
import Canon.Lemmas.Manifold.Pontryagin.BordismInvariance
import Canon.Lemmas.Manifold.Pontryagin.Coframe

/-!
# Transfer of tangent data

Tangent data are pulled back along a local diffeomorphism, and their form with them.  An embedding
of codimension zero carries data forward to its image, and data given on two open sets which agree
on the overlap glue.

## Main definitions

* `Manifold.TangentData.comap`: the data pulled back along a local diffeomorphism.
* `Manifold.TangentData.enlarge`: the data in a larger trivial bundle.
* `Manifold.TangentData.AgreeAt`: agreement of two data at a point.

## Main results

* `Manifold.TangentData.pullback_form_comap`, `form_enlarge`: the forms.
* `Manifold.TangentData.exists_pushforward`: data carried along an embedding.
* `Manifold.TangentData.exists_extension`: they continue over the whole manifold.
* `Manifold.exists_tangentData_of_two`: data glued from two open sets.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace TangentData

variable (D : TangentData I M F)

section Comap

variable [CompleteSpace E']

/-- The data pulled back along a local diffeomorphism. -/
def comap {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) : TangentData J N F where
  incl x := (D.incl (h x)).comp (show E' →L[ℝ] E from mfderiv J I h x)
  proj x := (show E' →L[ℝ] E from mfderiv J I h x).inverse.comp (D.proj (h x))
  proj_incl x v := by
    show (show E' →L[ℝ] E from mfderiv J I h x).inverse
      (D.proj (h x) (D.incl (h x) ((show E' →L[ℝ] E from mfderiv J I h x) v))) = v
    rw [D.proj_incl]
    exact (isInvertible_mfderiv (hh x)).inverse_apply_self v
  smooth_incl x := (show IsSmoothCoframeAt I (fun y => D.incl y) (h x) from
    D.smooth_incl (h x)).comp_mfderiv (hh x).contMDiffAt
  smooth_proj x := (show IsSmoothFrameAt I (fun y => D.proj y) (h x) from
    D.smooth_proj (h x)).mfderiv_inverse_comp (hh x).contMDiffAt
      (Eventually.of_forall fun y => isInvertible_mfderiv (hh y))

/-- The projection of the pulled back data. -/
theorem projector_comap {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) (x : N) :
    (D.comap hh).projector x = D.projector (h x) := by
  refine ContinuousLinearMap.ext fun w => ?_
  exact congrArg (D.incl (h x)) ((isInvertible_mfderiv (hh x)).self_apply_inverse _)

/-- The form of the pulled back data is the pull-back of the form. -/
theorem pullback_form_comap [FiniteDimensional ℝ F] {h : N → M}
    (hh : IsLocalDiffeomorph J I ∞ h) (x : N) :
    pullback J I h D.form x = (D.comap hh).form x :=
  D.pullback_form_eq (D.comap hh) (ContinuousLinearMap.id ℝ F) (ContinuousLinearMap.id ℝ F) 0
    (fun _ => rfl) (fun _ => rfl) ((hh x).mdifferentiableAt (by simp)) fun y => by
      rw [D.projector_comap hh y]
      simp

end Comap

/-- The data in a larger trivial bundle. -/
def enlarge (i : F →L[ℝ] G) (p : G →L[ℝ] F) (h : ∀ u, p (i u) = u) : TangentData I M G where
  incl x := i.comp (D.incl x)
  proj x := (D.proj x).comp p
  proj_incl x v := by
    show D.proj x (p (i (D.incl x v))) = v
    rw [h, D.proj_incl]
  smooth_incl x := (show IsSmoothCoframeAt I (fun y => D.incl y) x from D.smooth_incl x).clm_comp i
  smooth_proj x := (show IsSmoothFrameAt I (fun y => D.proj y) x from D.smooth_proj x).comp_clm p

/-- The form of the data in a larger trivial bundle is that of the data. -/
theorem form_enlarge [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (i : F →L[ℝ] G) (p : G →L[ℝ] F)
    (h : ∀ u, p (i u) = u) : (D.enlarge i p h).form = D.form := funext fun x => by
  have h1 := (D.enlarge i p h).pullback_form_eq D i p 0 h (fun _ => rfl) (x := x) (j := id)
    mdifferentiableAt_id fun y => ContinuousLinearMap.ext fun w => by
      simp [projector, enlarge]
  rw [← h1]
  ext v
  simp [pullback, mfderiv_id]

/-- Two tangent data agree at a point. -/
def AgreeAt (D D' : TangentData I M F) (x : M) : Prop :=
  D.incl x = D'.incl x ∧ D.proj x = D'.proj x

variable {D} {D' : TangentData I M F}

/-- Agreement at a point is symmetric. -/
theorem AgreeAt.symm {x : M} (h : D.AgreeAt D' x) : D'.AgreeAt D x := ⟨h.1.symm, h.2.symm⟩

/-- Agreement at a point is transitive. -/
theorem AgreeAt.trans {D'' : TangentData I M F} {x : M} (h : D.AgreeAt D' x)
    (h' : D'.AgreeAt D'' x) : D.AgreeAt D'' x :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Data which agree near a point have the same form there. -/
theorem form_eq_of_eventually_agreeAt [FiniteDimensional ℝ F] {x : M}
    (h : ∀ᶠ y in 𝓝 x, D.AgreeAt D' y) : D.form x = D'.form x := by
  have hP : D.projector =ᶠ[𝓝 x] D'.projector := h.mono fun y hy => by
    rw [projector, projector, hy.1, hy.2]
  ext v
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector x)
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i)) =
    -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D'.projector x)
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D'.projector x (v i))
  rw [hP.mfderiv_eq, hP.eq_of_nhds]

/-- Data which agree at a point agree there in a larger trivial bundle. -/
theorem AgreeAt.enlarge {x : M} (hx : D.AgreeAt D' x) (i : F →L[ℝ] G) (p : G →L[ℝ] F)
    (h : ∀ u, p (i u) = u) : (D.enlarge i p h).AgreeAt (D'.enlarge i p h) x :=
  ⟨congrArg i.comp hx.1, congrArg (fun L : F →L[ℝ] E => L.comp p) hx.2⟩

section ComapAgree

variable [CompleteSpace E']

/-- Data agree after the pull-back where they agree. -/
theorem AgreeAt.comap {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) {x : N}
    (hx : D.AgreeAt D' (h x)) : (D.comap hh).AgreeAt (D'.comap hh) x :=
  ⟨congrArg (fun L : E →L[ℝ] F => L.comp (show E' →L[ℝ] E from mfderiv J I h x)) hx.1,
    congrArg (fun L : F →L[ℝ] E => (show E' →L[ℝ] E from mfderiv J I h x).inverse.comp L) hx.2⟩

/-- Data agree where their pull-backs do. -/
theorem AgreeAt.of_comap {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) {x : N}
    (hx : (D.comap hh).AgreeAt (D'.comap hh) x) : D.AgreeAt D' (h x) := by
  have hd := isInvertible_mfderiv (hh x)
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · obtain ⟨u, rfl⟩ := hd.bijective.2 v
    exact DFunLike.congr_fun hx.1 u
  · have h1 := congrArg (show E' →L[ℝ] E from mfderiv J I h x) (DFunLike.congr_fun hx.2 w)
    exact (hd.self_apply_inverse _).symm.trans (h1.trans (hd.self_apply_inverse _))

/-- The pull-back along a composite. -/
theorem agreeAt_comap_comap [CompleteSpace E] {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [CompleteSpace E''] {H'' : Type*} [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q]
    [IsManifold K ∞ Q] {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) {g : Q → N}
    (hg : IsLocalDiffeomorph K J ∞ g) {k : Q → M} (hk : IsLocalDiffeomorph K I ∞ k)
    (hkg : ∀ x, k x = h (g x)) (x : Q) :
    ((D.comap hh).comap hg).AgreeAt (D.comap hk) x := by
  obtain rfl : k = h ∘ g := funext hkg
  have hc : (show E'' →L[ℝ] E from mfderiv K I (h ∘ g) x) =
      (show E' →L[ℝ] E from mfderiv J I h (g x)).comp
        (show E'' →L[ℝ] E' from mfderiv K J g x) :=
    mfderiv_comp x ((hh _).mdifferentiableAt (by simp)) ((hg x).mdifferentiableAt (by simp))
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · exact congrArg (D.incl (h (g x))) (DFunLike.congr_fun hc v).symm
  · refine (isInvertible_mfderiv (hk x)).bijective.1 ?_
    refine Eq.trans ?_ ((isInvertible_mfderiv (hk x)).self_apply_inverse _).symm
    refine (DFunLike.congr_fun hc _).trans ?_
    refine (congrArg (show E' →L[ℝ] E from mfderiv J I h (g x))
      ((isInvertible_mfderiv (hg x)).self_apply_inverse _)).trans ?_
    exact (isInvertible_mfderiv (hh (g x))).self_apply_inverse _

/-- The pull-back along the identity. -/
theorem agreeAt_comap_id [CompleteSpace E] (D : TangentData I M F)
    (h : IsLocalDiffeomorph I I ∞ (id : M → M)) (x : M) : (D.comap h).AgreeAt D x := by
  have hd : (show E →L[ℝ] E from mfderiv I I (id : M → M) x) = ContinuousLinearMap.id ℝ E :=
    mfderiv_id
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · exact congrArg (fun L : E →L[ℝ] E => D.incl x (L v)) hd
  · refine (congrArg (fun L : E →L[ℝ] E => L.inverse (D.proj x w)) hd).trans ?_
    rw [ContinuousLinearMap.inverse_id]
    rfl

/-- The form vanishes where its pull-back does. -/
theorem form_comap_eq_zero_iff [FiniteDimensional ℝ F] {h : N → M}
    (hh : IsLocalDiffeomorph J I ∞ h) {x : N} : (D.comap hh).form x = 0 ↔ D.form (h x) = 0 := by
  rw [← D.pullback_form_comap hh x]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · ext v
    obtain ⟨u, rfl⟩ : ∃ u : Fin 4 → TangentSpace J x, (fun i => mfderiv J I h x (u i)) = v :=
      ⟨fun i => ((isInvertible_mfderiv (hh x)).bijective.2 (v i)).choose,
        funext fun i => ((isInvertible_mfderiv (hh x)).bijective.2 (v i)).choose_spec⟩
    exact DFunLike.congr_fun hx u
  · ext v
    rw [pullback_apply, hx]
    rfl

/-- Let two data agree after pull-backs along `ι` and `j`.  Then the form of the first, pulled back
along a map `f` with `f ∘ j = ι`, is that of the second on the image of `j`. -/
theorem pullback_form_eq_of_agreeAt [FiniteDimensional ℝ F] {E'' : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q]
    [IsManifold K ∞ Q] (D₁ : TangentData K Q F) {ι : N → M} (hι : IsLocalDiffeomorph J I ∞ ι)
    {j : N → Q} (hj : IsLocalDiffeomorph J K ∞ j) {z : N}
    (h : ∀ᶠ y in 𝓝 z, (D.comap hι).AgreeAt (D₁.comap hj) y) {f : Q → M}
    (hf : MDifferentiableAt K I f (j z)) (hfj : ∀ y, f (j y) = ι y) :
    pullback K I f D.form (j z) = D₁.form (j z) := by
  ext v
  obtain ⟨u, rfl⟩ : ∃ u : Fin 4 → TangentSpace J z, (fun i => mfderiv J K j z (u i)) = v :=
    ⟨fun i => ((isInvertible_mfderiv (hj z)).bijective.2 (v i)).choose,
      funext fun i => ((isInvertible_mfderiv (hj z)).bijective.2 (v i)).choose_spec⟩
  have h1 := (D.pullback_form_comap hι z).trans
    ((form_eq_of_eventually_agreeAt h).trans (D₁.pullback_form_comap hj z).symm)
  have h2 := DFunLike.congr_fun h1 u
  refine Eq.trans ?_ h2
  have hc := mfderiv_comp z hf ((hj z).mdifferentiableAt (by simp))
  rw [show f ∘ j = ι from funext hfj] at hc
  show D.form (f (j z)) (fun i => mfderiv K I f (j z) (mfderiv J K j z (u i))) =
    D.form (ι z) fun i => mfderiv J I ι z (u i)
  rw [hc, ← hfj]
  rfl

end ComapAgree

/-- **Data carried along an embedding** of codimension zero. -/
theorem exists_pushforward [CompleteSpace E] [Nonempty N] (D : TangentData J N F) {h : N → M}
    (hh : IsLocalDiffeomorph J I ∞ h) (hinj : Injective h) :
    ∃ (Φ : M → E →L[ℝ] F) (Ψ : M → F →L[ℝ] E),
      (∀ x ∈ range h, IsSmoothCoframeAt I Φ x ∧ IsSmoothFrameAt I Ψ x ∧ ∀ v, Ψ x (Φ x v) = v) ∧
      ∀ p, (Φ (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) = D.incl p ∧
        Ψ (h p) = (show E' →L[ℝ] E from mfderiv J I h p).comp (D.proj p) := by
  have hopen : IsOpen (range h) := hh.isLocalHomeomorph.isOpenMap.isOpen_range
  set g : M → N := invFun h
  have hgh : ∀ p, g (h p) = p := leftInverse_invFun hinj
  have hg : ∀ p, IsLocalDiffeomorphAt I J ∞ g (h p) := fun p => by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hh p).localInverse_isLocalDiffeomorphAt ?_
    filter_upwards [(hh p).localInverse.open_source.mem_nhds (hh p).localInverse_mem_source]
      with z hz
    conv_rhs => rw [← (hh p).localInverse_right_inv hz]
    exact (hgh _).symm
  have hdg : ∀ p v, (show E →L[ℝ] E' from mfderiv I J g (h p))
      ((show E' →L[ℝ] E from mfderiv J I h p) v) = v := fun p v => by
    have h1 := mfderiv_comp p ((hg p).mdifferentiableAt (by simp))
      ((hh p).mdifferentiableAt (by simp))
    rw [show g ∘ h = id from funext hgh, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hinv : ∀ p w, (show E →L[ℝ] E' from mfderiv I J g (h p)).inverse w =
      (show E' →L[ℝ] E from mfderiv J I h p) w := fun p w => by
    refine (isInvertible_mfderiv (hg p)).bijective.1 ?_
    rw [(isInvertible_mfderiv (hg p)).self_apply_inverse, hdg]
  refine ⟨fun x => (D.incl (g x)).comp (show E →L[ℝ] E' from mfderiv I J g x),
    fun x => (show E →L[ℝ] E' from mfderiv I J g x).inverse.comp (D.proj (g x)), ?_, fun p => ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨(show IsSmoothCoframeAt J (fun y => D.incl y) (g (h p)) from
      D.smooth_incl _).comp_mfderiv (hg p).contMDiffAt,
      (show IsSmoothFrameAt J (fun y => D.proj y) (g (h p)) from
        D.smooth_proj _).mfderiv_inverse_comp (hg p).contMDiffAt ?_, fun v => ?_⟩
    · refine eventually_of_mem (hopen.mem_nhds (mem_range_self p)) ?_
      rintro _ ⟨q, rfl⟩
      exact isInvertible_mfderiv (hg q)
    · show (show E →L[ℝ] E' from mfderiv I J g (h p)).inverse (D.proj _ (D.incl _ _)) = v
      rw [D.proj_incl]
      exact (isInvertible_mfderiv (hg p)).inverse_apply_self v
  · refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
    · show D.incl (g (h p)) ((show E →L[ℝ] E' from mfderiv I J g (h p))
        ((show E' →L[ℝ] E from mfderiv J I h p) v)) = D.incl p v
      rw [hdg, hgh]
    · show (show E →L[ℝ] E' from mfderiv I J g (h p)).inverse (D.proj (g (h p)) w) = _
      rw [hinv, hgh]
      rfl

/-- **Data on an embedded manifold continue**, in a larger trivial bundle, from any closed subset of
the image over the whole manifold. -/
theorem exists_extension [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [CompleteSpace E']
    (D : TangentData J N F) {h : N → M} (hh : IsLocalDiffeomorph J I ∞ h) (hinj : Injective h)
    {C : Set M} (hC : IsClosed C) (hCh : C ⊆ range h) :
    ∃ (n : ℕ) (D' : TangentData I M (F × (Fin n → E))) (U : Set M), IsOpen U ∧ C ⊆ U ∧
      ∀ p, h p ∈ U → (D'.comap hh).AgreeAt (D.enlarge (ContinuousLinearMap.inl ℝ F (Fin n → E))
        (ContinuousLinearMap.fst ℝ F (Fin n → E)) fun _ => rfl) p := by
  rcases isEmpty_or_nonempty N with hN | hN
  · obtain ⟨n, D', -⟩ := exists_tangentData_eq_of_isClosed (I := I) (M := M) (V := F)
      (U := ∅) (C := ∅) isOpen_empty isClosed_empty Subset.rfl (Φ := 0) (Ψ := 0)
      (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    exact ⟨n, D', univ, isOpen_univ, subset_univ C, fun p => (hN.false p).elim⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, Ψ, hΦ, hΦh⟩ := D.exists_pushforward hh hinj
  obtain ⟨n, D', hD'⟩ := exists_tangentData_eq_of_isClosed (I := I) (V := F)
    hh.isLocalHomeomorph.isOpenMap.isOpen_range hC hCh (Φ := Φ) (Ψ := Ψ)
    (fun x hx => (hΦ x hx).1) (fun x hx => (hΦ x hx).2.1) fun x hx => (hΦ x hx).2.2
  obtain ⟨U, hU, hCU, hUD⟩ := eventually_nhdsSet_iff_exists.1 hD'
  refine ⟨n, D', U, hU, hCU, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hUD _ hp
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
  · exact (DFunLike.congr_fun h1 _).trans
      (congrArg (ContinuousLinearMap.inl ℝ F _) (DFunLike.congr_fun (hΦh p).1 v))
  · refine (isInvertible_mfderiv (hh p)).bijective.1 ?_
    refine ((isInvertible_mfderiv (hh p)).self_apply_inverse _).trans ?_
    exact (DFunLike.congr_fun h2 w).trans (DFunLike.congr_fun (hΦh p).2 w.1)

end TangentData

/-- **Data given on two open sets which agree on the overlap glue.** -/
theorem exists_tangentData_of_two {S T : Set M} (hS : IsOpen S) (hT : IsOpen T)
    (hST : S ∪ T = univ) {Φ₁ Φ₂ : M → E →L[ℝ] F} {Ψ₁ Ψ₂ : M → F →L[ℝ] E}
    (h₁ : ∀ x ∈ S, IsSmoothCoframeAt I Φ₁ x ∧ IsSmoothFrameAt I Ψ₁ x ∧ ∀ v, Ψ₁ x (Φ₁ x v) = v)
    (h₂ : ∀ x ∈ T, IsSmoothCoframeAt I Φ₂ x ∧ IsSmoothFrameAt I Ψ₂ x ∧ ∀ v, Ψ₂ x (Φ₂ x v) = v)
    (h : ∀ x ∈ S, x ∈ T → Φ₁ x = Φ₂ x ∧ Ψ₁ x = Ψ₂ x) :
    ∃ D : TangentData I M F, (∀ x ∈ S, D.incl x = Φ₁ x ∧ D.proj x = Ψ₁ x) ∧
      ∀ x ∈ T, D.incl x = Φ₂ x ∧ D.proj x = Ψ₂ x := by
  classical
  have hT' : ∀ x ∉ S, x ∈ T := fun x hx => (hST.ge (mem_univ x)).resolve_left hx
  have hev : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, Φ₂ y = (if y ∈ S then Φ₁ y else Φ₂ y) ∧
      Ψ₂ y = (if y ∈ S then Ψ₁ y else Ψ₂ y) := fun x hx => by
    filter_upwards [hT.mem_nhds hx] with y hy
    split_ifs with hyS
    · exact ⟨(h y hyS hy).1.symm, (h y hyS hy).2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hev' : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Φ₁ y = (if y ∈ S then Φ₁ y else Φ₂ y) ∧
      Ψ₁ y = (if y ∈ S then Ψ₁ y else Ψ₂ y) := fun x hx => by
    filter_upwards [hS.mem_nhds hx] with y hy
    simp [hy]
  have hsm : ∀ x, IsSmoothCoframeAt I (fun y => if y ∈ S then Φ₁ y else Φ₂ y) x ∧
      IsSmoothFrameAt I (fun y => if y ∈ S then Ψ₁ y else Ψ₂ y) x := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨(h₁ x hx).1.congr_of_eventuallyEq ((hev' x hx).mono fun y hy => by
          simp only [← hy.1]), (h₁ x hx).2.1.congr_of_eventuallyEq ((hev' x hx).mono fun y hy => by
          simp only [← hy.2])⟩
    · exact ⟨(h₂ x (hT' x hx)).1.congr_of_eventuallyEq ((hev x (hT' x hx)).mono fun y hy => by
          simp only [← hy.1]), (h₂ x (hT' x hx)).2.1.congr_of_eventuallyEq
            ((hev x (hT' x hx)).mono fun y hy => by simp only [← hy.2])⟩
  refine ⟨{ incl := fun x => if x ∈ S then Φ₁ x else Φ₂ x
            proj := fun x => if x ∈ S then Ψ₁ x else Ψ₂ x
            proj_incl := fun x v => ?_
            smooth_incl := fun x => (hsm x).1
            smooth_proj := fun x => (hsm x).2 }, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · simp only [if_pos hx]
      exact (h₁ x hx).2.2 v
    · simp only [if_neg hx]
      exact (h₂ x (hT' x hx)).2.2 v
  · exact ⟨if_pos hx, if_pos hx⟩
  · exact ⟨((hev x hx).self_of_nhds.1).symm, ((hev x hx).self_of_nhds.2).symm⟩

/-- **Data on two manifolds glue** on a manifold covered by embedded copies of open parts of them,
when their pull-backs to a manifold which parametrises the overlap agree. -/
theorem TangentData.exists_glue [CompleteSpace E] [CompleteSpace E'] {N' : Type*}
    [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J ∞ N'] [Nonempty N] [Nonempty N']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E''] {H'' : Type*}
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H'' Q] [IsManifold K ∞ Q] (D : TangentData J N F) (D' : TangentData J N' F)
    {ι : N → M} {ι' : N' → M} (hι : IsLocalDiffeomorph J I ∞ ι)
    (hι' : IsLocalDiffeomorph J I ∞ ι') (hi : Injective ι) (hi' : Injective ι') {S : Set N}
    {S' : Set N'} (hS : IsOpen S) (hS' : IsOpen S') (hc : ι '' S ∪ ι' '' S' = univ) {r : Q → N}
    {r' : Q → N'} (hr : IsLocalDiffeomorph K J ∞ r) (hr' : IsLocalDiffeomorph K J ∞ r')
    (hrr : ∀ q, ι (r q) = ι' (r' q))
    (hov : ∀ x ∈ S, ∀ z ∈ S', ι x = ι' z →
      ∃ q, r q = x ∧ (D.comap hr).AgreeAt (D'.comap hr') q) :
    ∃ D₁ : TangentData I M F, (∀ x ∈ S, (D₁.comap hι).AgreeAt D x) ∧
      ∀ x ∈ S', (D₁.comap hι').AgreeAt D' x := by
  obtain ⟨Φ, Ψ, hΦ, hΦι⟩ := D.exists_pushforward hι hi
  obtain ⟨Φ', Ψ', hΦ', hΦι'⟩ := D'.exists_pushforward hι' hi'
  have hover : ∀ x ∈ ι '' S, x ∈ ι' '' S' → Φ x = Φ' x ∧ Ψ x = Ψ' x := by
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    obtain ⟨q, rfl, hq⟩ := hov x hx z hz hzx.symm
    obtain rfl : r' q = z := hi' ((hrr q).symm.trans hzx.symm)
    have hd : ∀ u, (show E' →L[ℝ] E from mfderiv J I ι (r q))
        ((show E'' →L[ℝ] E' from mfderiv K J r q) u) =
        (show E' →L[ℝ] E from mfderiv J I ι' (r' q))
          ((show E'' →L[ℝ] E' from mfderiv K J r' q) u) := fun u => by
      have h1 := mfderiv_comp q ((hι _).mdifferentiableAt (by simp))
        ((hr q).mdifferentiableAt (by simp))
      rw [show ι ∘ r = ι' ∘ r' from funext hrr, mfderiv_comp q ((hι' _).mdifferentiableAt (by simp))
        ((hr' q).mdifferentiableAt (by simp))] at h1
      exact (DFunLike.congr_fun h1 u).symm
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun w => ?_⟩
    · obtain ⟨u, rfl⟩ := (isInvertible_mfderiv (hι (r q))).bijective.2 v
      obtain ⟨u, rfl⟩ := (isInvertible_mfderiv (hr q)).bijective.2 u
      refine (DFunLike.congr_fun (hΦι (r q)).1 _).trans ((DFunLike.congr_fun hq.1 u).trans ?_)
      rw [hd, hrr]
      exact (DFunLike.congr_fun (hΦι' (r' q)).1 _).symm
    · rw [(hΦι (r q)).2, hrr, (hΦι' (r' q)).2]
      have h1 := DFunLike.congr_fun hq.2 w
      have h2 := hd ((D.comap hr).proj q w)
      refine Eq.trans ?_ (h2.trans ?_)
      · exact congrArg _ ((isInvertible_mfderiv (hr q)).self_apply_inverse _).symm
      · rw [h1]
        exact congrArg _ ((isInvertible_mfderiv (hr' q)).self_apply_inverse _)
  obtain ⟨D₁, hD, hD'⟩ := exists_tangentData_of_two (hι.isLocalHomeomorph.isOpenMap _ hS)
    (hι'.isLocalHomeomorph.isOpenMap _ hS') hc (Φ₁ := Φ) (Φ₂ := Φ') (Ψ₁ := Ψ) (Ψ₂ := Ψ')
    (fun x hx => hΦ x (image_subset_range _ _ hx))
    (fun x hx => hΦ' x (image_subset_range _ _ hx)) hover
  refine ⟨D₁, fun x hx => ⟨?_, ContinuousLinearMap.ext fun w => ?_⟩,
    fun x hx => ⟨?_, ContinuousLinearMap.ext fun w => ?_⟩⟩
  · exact (congrArg (fun L : E →L[ℝ] F => L.comp (show E' →L[ℝ] E from mfderiv J I ι x))
      (hD _ (mem_image_of_mem ι hx)).1).trans (hΦι x).1
  · refine (congrArg (fun L : F →L[ℝ] E => (show E' →L[ℝ] E from mfderiv J I ι x).inverse (L w))
      ((hD _ (mem_image_of_mem ι hx)).2.trans (hΦι x).2)).trans ?_
    exact (isInvertible_mfderiv (hι x)).inverse_apply_self _
  · exact (congrArg (fun L : E →L[ℝ] F => L.comp (show E' →L[ℝ] E from mfderiv J I ι' x))
      (hD' _ (mem_image_of_mem ι' hx)).1).trans (hΦι' x).1
  · refine (congrArg (fun L : F →L[ℝ] E => (show E' →L[ℝ] E from mfderiv J I ι' x).inverse (L w))
      ((hD' _ (mem_image_of_mem ι' hx)).2.trans (hΦι' x).2)).trans ?_
    exact (isInvertible_mfderiv (hι' x)).inverse_apply_self _

end Manifold

end
