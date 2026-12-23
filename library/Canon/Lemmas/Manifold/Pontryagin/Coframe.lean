/-
Smooth coframes, and tangent data constant in a coframe.
-/
import Canon.Lemmas.Manifold.Pontryagin.DataExists
import Canon.Lemmas.Manifold.SmoothCoframe
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Coframes and the data constant in them

A coframe is a family of linear maps of the tangent spaces into a vector space, a frame one of
linear maps into them; they are smooth when their readings in charts are.  Smooth coframes pull
back along smooth maps, and the inverse of a smooth invertible coframe is a smooth frame.  Tangent
data are constant in a coframe carried by an open embedding when injection and left inverse are
fixed linear maps composed with it; their projections are then constant.

## Main definitions

* `Manifold.IsSmoothCoframeAt`, `Manifold.IsSmoothFrameAt`: smoothness in charts.
* `Manifold.TangentData.IsConstantIn`: data constant in a coframe.

## Main results

* `Manifold.exists_pushforward_coframe`: coframes go along open embeddings.
* `Manifold.exists_tangentData_isConstantIn`: data constant in a coframe near a closed set.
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
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The inverse of an invertible smooth frame is a smooth coframe. -/
theorem IsSmoothFrameAt.inverse [CompleteSpace P] {Ψ : M → P →L[ℝ] E} {x : M}
    (hΨ : IsSmoothFrameAt I Ψ x) (h : ∀ᶠ y in 𝓝 x, (Ψ y).IsInvertible) :
    IsSmoothCoframeAt I (fun y => (Ψ y).inverse) x := by
  have key : ∀ᶠ y in 𝓝 x, ((tangentCoordChange I y x y).comp (Ψ y)).IsInvertible ∧
      ((tangentCoordChange I y x y).comp (Ψ y)).inverse =
        (Ψ y).inverse.comp (tangentCoordChange I x y y) := by
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x] with y ⟨e, he⟩ hy
    obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hy
    rw [← he, ← hB, ← hB', ContinuousLinearEquiv.comp_coe, ContinuousLinearMap.inverse_equiv,
      ContinuousLinearMap.inverse_equiv]
    exact ⟨⟨_, rfl⟩, rfl⟩
  obtain ⟨e, he⟩ := key.self_of_nhds.1
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      ((tangentCoordChange I x x x).comp (Ψ x)) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  unfold IsSmoothFrameAt at hΨ
  refine (ContDiffAt.comp_contMDiffAt (x := x)
    (f := fun y => (tangentCoordChange I y x y).comp (Ψ y)) hi hΨ).congr_of_eventuallyEq ?_
  filter_upwards [key] with y hy
  exact hy.2.symm

/-- A smooth frame read back along a map with invertible differentials is smooth. -/
theorem IsSmoothFrameAt.mfderiv_inverse_comp [CompleteSpace E] {Ψ : N → P →L[ℝ] E'} {g : M → N}
    {x : M} (hΨ : IsSmoothFrameAt J Ψ (g x)) (hg : ContMDiffAt I J ∞ g x)
    (h : ∀ᶠ y in 𝓝 x, (show E →L[ℝ] E' from mfderiv I J g y).IsInvertible) :
    IsSmoothFrameAt I
      (fun y => (show E →L[ℝ] E' from mfderiv I J g y).inverse.comp (Ψ (g y))) x := by
  have key : ∀ᶠ y in 𝓝 x, (inTangentCoordinates I J id g (mfderiv I J g) x y).IsInvertible ∧
      (inTangentCoordinates I J id g (mfderiv I J g) x y).inverse.comp
          ((tangentCoordChange J (g y) (g x) (g y)).comp (Ψ (g y))) =
        (tangentCoordChange I y x y).comp
          ((show E →L[ℝ] E' from mfderiv I J g y).inverse.comp (Ψ (g y))) := by
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x,
      hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (g x))]
      with y ⟨e, he⟩ hy hgy
    obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hy
    obtain ⟨C, hC, hC'⟩ := exists_coordChange_equiv (I := J) hgy
    rw [inTangentCoordinates_mfderiv_eq g hy hgy, ← he, ← hB, ← hB', ← hC',
      ContinuousLinearEquiv.comp_coe, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
    refine ⟨⟨_, rfl⟩, ContinuousLinearMap.ext fun v => ?_⟩
    simp
  obtain ⟨e, he⟩ := key.self_of_nhds.1
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      (inTangentCoordinates I J id g (mfderiv I J g) x x) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  refine ((hi.comp_contMDiffAt (hg.mfderiv_const (by simp))).clm_comp
    (hΨ.comp x hg)).congr_of_eventuallyEq ?_
  filter_upwards [key] with y hy
  exact hy.2.symm

/-- A smooth coframe stays smooth when composed with a fixed linear map. -/
theorem IsSmoothCoframeAt.clm_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Φ : M → E →L[ℝ] P} {x : M} (hΦ : IsSmoothCoframeAt I Φ x) (A : P →L[ℝ] Q) :
    IsSmoothCoframeAt I (fun y => A.comp (Φ y)) x :=
  contMDiffAt_const.clm_comp hΦ

/-- A smooth frame stays smooth when composed with a fixed linear map. -/
theorem IsSmoothFrameAt.comp_clm {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Ψ : M → P →L[ℝ] E} {x : M} (hΨ : IsSmoothFrameAt I Ψ x) (B : Q →L[ℝ] P) :
    IsSmoothFrameAt I (fun y => (Ψ y).comp B) x :=
  hΨ.clm_comp contMDiffAt_const

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The differential of a local diffeomorphism is invertible. -/
theorem isInvertible_mfderiv {g : M → N} {y : M} (hg : IsLocalDiffeomorphAt I J ∞ g y) :
    (show E →L[ℝ] E' from mfderiv I J g y).IsInvertible :=
  ⟨hg.mfderivToContinuousLinearEquiv (by simp),
    hg.mfderivToContinuousLinearEquiv_coe (by simp)⟩

namespace TangentData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data are **constant in the coframe** `Θ`, carried by `h`, on `S`: their injection and left
inverse at `h p` are fixed linear maps composed with it. -/
def IsConstantIn (D : TangentData I M F) (h : N → M) (Θ : N → E' →L[ℝ] P) (S : Set N) : Prop :=
  ∃ (A : P →L[ℝ] F) (B : F →L[ℝ] P), ∀ p ∈ S,
    (D.incl (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) = A.comp (Θ p) ∧
    D.proj (h p) = (show E' →L[ℝ] E from mfderiv J I h p).comp ((Θ p).inverse.comp B)

variable {D : TangentData I M F} {h : N → M} {Θ : N → E' →L[ℝ] P} {S : Set N}

omit [IsManifold J ∞ N] in
/-- Constancy on a set gives it on each of its subsets. -/
theorem IsConstantIn.mono (hD : D.IsConstantIn (J := J) h Θ S) {T : Set N} (hTS : T ⊆ S) :
    D.IsConstantIn (J := J) h Θ T :=
  let ⟨A, B, hAB⟩ := hD
  ⟨A, B, fun p hp => hAB p (hTS hp)⟩

omit [IsManifold J ∞ N] in
/-- Constancy in a coframe carried by a map passes to a coframe related to it by a fixed linear
equivalence and a map with invertible differentials. -/
theorem IsConstantIn.comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N'] {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (hD : D.IsConstantIn (J := J) h Θ S) {k : N' → N} {Θ' : N' → E'' →L[ℝ] Q}
    (R : Q ≃L[ℝ] P) {T : Set N'} (hkT : ∀ q ∈ T, k q ∈ S)
    (hh : ∀ q ∈ T, MDifferentiableAt J I h (k q)) (hk : ∀ q ∈ T, MDifferentiableAt K J k q)
    (hΘ : ∀ q ∈ T, (Θ (k q)).IsInvertible) (hΘ' : ∀ q ∈ T, (Θ' q).IsInvertible)
    (hrel : ∀ q ∈ T, (Θ (k q)).comp (show E'' →L[ℝ] E' from mfderiv K J k q) =
      (R : Q →L[ℝ] P).comp (Θ' q)) :
    D.IsConstantIn (J := K) (h ∘ k) Θ' T := by
  obtain ⟨A, B, hAB⟩ := hD
  refine ⟨A.comp (R : Q →L[ℝ] P), (R.symm : P →L[ℝ] Q).comp B, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hAB _ (hkT q hq)
  have hcomp : (show E'' →L[ℝ] E from mfderiv K I (h ∘ k) q) =
      (show E' →L[ℝ] E from mfderiv J I h (k q)).comp
        (show E'' →L[ℝ] E' from mfderiv K J k q) := mfderiv_comp q (hh q hq) (hk q hq)
  rw [hcomp]
  refine ⟨?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, show (h ∘ k) q = h (k q) from rfl, h1,
      ContinuousLinearMap.comp_assoc, hrel q hq, ContinuousLinearMap.comp_assoc]
  · rw [show (h ∘ k) q = h (k q) from rfl, h2]
    ext w
    show (show E' →L[ℝ] E from mfderiv J I h (k q)) ((Θ (k q)).inverse (B w)) =
      (show E' →L[ℝ] E from mfderiv J I h (k q))
        ((show E'' →L[ℝ] E' from mfderiv K J k q) ((Θ' q).inverse (R.symm (B w))))
    congr 1
    obtain ⟨e, he⟩ := hΘ q hq
    have h3 := DFunLike.congr_fun (hrel q hq) ((Θ' q).inverse (R.symm (B w)))
    simp only [ContinuousLinearMap.comp_apply, (hΘ' q hq).self_apply_inverse,
      ContinuousLinearEquiv.coe_coe, R.apply_symm_apply] at h3
    rw [← he, ContinuousLinearMap.inverse_equiv]
    rw [← he] at h3
    exact (e.symm_apply_eq).2 h3.symm

omit [IsManifold J ∞ N] in
/-- The projections of data constant in a coframe are constant. -/
theorem IsConstantIn.exists_projector_eq (hD : D.IsConstantIn (J := J) h Θ S)
    (hΘ : ∀ p ∈ S, (Θ p).IsInvertible) :
    ∃ P₀ : F →L[ℝ] F, ∀ p ∈ S, D.projector (h p) = P₀ := by
  obtain ⟨A, B, hAB⟩ := hD
  refine ⟨A.comp B, fun p hp => ?_⟩
  show (D.incl (h p)).comp (D.proj (h p)) = _
  rw [(hAB p hp).2]
  ext w
  show D.incl (h p) ((show E' →L[ℝ] E from mfderiv J I h p) ((Θ p).inverse (B w))) = A (B w)
  exact (DFunLike.congr_fun (hAB p hp).1 ((Θ p).inverse (B w))).trans
    (congrArg A ((hΘ p hp).self_apply_inverse (B w)))

end TangentData

/-- **The coframe carried by an open embedding.**  An invertible smooth coframe on `N` goes to one
on the image of an injective local diffeomorphism. -/
theorem exists_pushforward_coframe [CompleteSpace E] [Nonempty N] {h : N → M}
    (hh : IsLocalDiffeomorph J I ∞ h) (hinj : Injective h) {Θ : N → E' →L[ℝ] P}
    (hΘ : ∀ p, IsSmoothCoframeAt J Θ p) (hΘi : ∀ p, (Θ p).IsInvertible) :
    ∃ Φ : M → E →L[ℝ] P, (∀ x ∈ range h, IsSmoothCoframeAt I Φ x ∧
        IsSmoothFrameAt I (fun y => (Φ y).inverse) x ∧ (Φ x).IsInvertible) ∧
      ∀ p, (Φ (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) = Θ p ∧
        (Φ (h p)).inverse = (show E' →L[ℝ] E from mfderiv J I h p).comp (Θ p).inverse := by
  have hopen : IsOpen (range h) := hh.isLocalHomeomorph.isOpenMap.isOpen_range
  set g : M → N := invFun h
  have hgh : ∀ p, g (h p) = p := leftInverse_invFun hinj
  have hg : ∀ p, g =ᶠ[𝓝 (h p)] (hh p).localInverse := fun p => by
    filter_upwards [(hh p).localInverse.open_source.mem_nhds (hh p).localInverse_mem_source]
      with z hz
    conv_lhs => rw [← (hh p).localInverse_right_inv hz]
    exact hgh _
  have hgd : ∀ p, ContMDiffAt I J ∞ g (h p) := fun p =>
    (hh p).localInverse_contMDiffAt.congr_of_eventuallyEq (hg p)
  have hdg : ∀ p v, (show E →L[ℝ] E' from mfderiv I J g (h p))
      ((show E' →L[ℝ] E from mfderiv J I h p) v) = v := fun p v => by
    rw [show (show E →L[ℝ] E' from mfderiv I J g (h p)) =
      mfderiv I J (hh p).localInverse (h p) from (hg p).mfderiv_eq]
    exact ((hh p).mfderivToContinuousLinearEquiv (by simp)).left_inv v
  have hdg' : ∀ p v, (show E' →L[ℝ] E from mfderiv J I h p)
      ((show E →L[ℝ] E' from mfderiv I J g (h p)) v) = v := fun p v => by
    rw [show (show E →L[ℝ] E' from mfderiv I J g (h p)) =
      mfderiv I J (hh p).localInverse (h p) from (hg p).mfderiv_eq]
    exact ((hh p).mfderivToContinuousLinearEquiv (by simp)).right_inv v
  set Φ : M → E →L[ℝ] P := fun x => (Θ (g x)).comp (show E →L[ℝ] E' from mfderiv I J g x)
  have hΦ : ∀ p, (Φ (h p)).comp (show E' →L[ℝ] E from mfderiv J I h p) = Θ p ∧
      (Φ (h p)).IsInvertible ∧
      (Φ (h p)).inverse = (show E' →L[ℝ] E from mfderiv J I h p).comp (Θ p).inverse := fun p => by
    obtain ⟨e, he⟩ := hΘi p
    let d : E ≃L[ℝ] E' := ContinuousLinearEquiv.equivOfInverse
      (show E →L[ℝ] E' from mfderiv I J g (h p)) (show E' →L[ℝ] E from mfderiv J I h p)
      (hdg' p) (hdg p)
    have h' : Φ (h p) = ((d.trans e : E ≃L[ℝ] P) : E →L[ℝ] P) := by
      ext v
      show Θ (g (h p)) ((show E →L[ℝ] E' from mfderiv I J g (h p)) v) = e (d v)
      rw [hgh, ← he]
      rfl
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
    · show Θ (g (h p)) ((show E →L[ℝ] E' from mfderiv I J g (h p))
        ((show E' →L[ℝ] E from mfderiv J I h p) v)) = Θ p v
      rw [hgh, hdg]
    · rw [h', ← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
      exact ⟨⟨_, rfl⟩, rfl⟩
  have hsm : ∀ x ∈ range h, IsSmoothCoframeAt I Φ x := by
    rintro _ ⟨p, rfl⟩
    exact IsSmoothCoframeAt.comp_mfderiv ((hgh p).symm ▸ hΘ p) (hgd p)
  have hinv : ∀ x ∈ range h, (Φ x).IsInvertible := by
    rintro _ ⟨p, rfl⟩
    exact (hΦ p).2.1
  exact ⟨Φ, fun x hx => ⟨hsm x hx,
    (hsm x hx).inverse (eventually_of_mem (hopen.mem_nhds hx) hinv), hinv x hx⟩,
    fun p => ⟨(hΦ p).1, (hΦ p).2.2⟩⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Data constant in a coframe near a closed set.**  An open embedding carries a smooth
invertible coframe to data which are constant in it near any closed subset of the image. -/
theorem exists_tangentData_isConstantIn [CompleteSpace E'] {h : N → M}
    (hh : IsLocalDiffeomorph J I ∞ h) (hinj : Injective h) {Θ : N → E' →L[ℝ] P}
    (hΘ : ∀ p, IsSmoothCoframeAt J Θ p) (hΘi : ∀ p, (Θ p).IsInvertible)
    {C : Set M} (hC : IsClosed C) (hCh : C ⊆ range h) :
    ∃ (n : ℕ) (D : TangentData I M (P × (Fin n → E))) (U : Set M),
      IsOpen U ∧ C ⊆ U ∧ D.IsConstantIn (J := J) h Θ (h ⁻¹' U) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · obtain ⟨n, D, -⟩ := exists_tangentData_eq_of_isClosed (I := I) (M := M) (V := P)
      (U := ∅) (C := ∅) isOpen_empty isClosed_empty Subset.rfl (Φ := 0) (Ψ := 0)
      (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    exact ⟨n, D, univ, isOpen_univ, subset_univ C,
      ContinuousLinearMap.inl ℝ P _, ContinuousLinearMap.fst ℝ P _, fun p => (hN.false p).elim⟩
  obtain ⟨Φ, hΦ, hΦh⟩ := exists_pushforward_coframe hh hinj hΘ hΘi
  obtain ⟨n, D, hD⟩ := exists_tangentData_eq_of_isClosed (I := I) (V := P)
    hh.isLocalHomeomorph.isOpenMap.isOpen_range hC hCh (Φ := Φ) (Ψ := fun x => (Φ x).inverse)
    (fun x hx => (hΦ x hx).1) (fun x hx => (hΦ x hx).2.1)
    fun x hx v => (hΦ x hx).2.2.inverse_apply_self v
  obtain ⟨U, hU, hCU, hUD⟩ := eventually_nhdsSet_iff_exists.1 hD
  refine ⟨n, D, U, hU, hCU, ContinuousLinearMap.inl ℝ P _, ContinuousLinearMap.fst ℝ P _,
    fun p hp => ⟨?_, ?_⟩⟩
  · rw [(hUD _ hp).1, ContinuousLinearMap.comp_assoc, (hΦh p).1]
  · rw [(hUD _ hp).2, (hΦh p).2]
    rfl

end Manifold

end
