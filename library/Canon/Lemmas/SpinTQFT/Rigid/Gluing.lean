/-
Spin structures in rigid form glue along a seam.
-/
import Canon.Lemmas.SpinTQFT.Rigid.ClosedGluing
import Canon.Lemmas.SpinTQFT.Rigid.Collapse
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames

/-!
# Gluing spin structures in rigid form

Let two closed pieces cover an oriented manifold and meet in the seam of a bicollar.  Spin
structures in rigid form on the pieces that agree on frames made from the seam glue, and the
glued structure is unique up to a change of marks that fixes the prescribed frames.

## Main results

* `Manifold.IsSeamCover.existsUnique_comap`: structures equal over the seam come from exactly one.
* `Manifold.IsSeamCover.exists_glue`: structures equal on adapted frames glue.
* `Manifold.IsSeamCover.exists_gauge_of_glue`: two gluings differ by marks that fix the prescribed
  frames.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type v} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {M₁ : Type v} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type v} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The maps `e₁`, `e₂` present the oriented manifold `X` as the union of two closed pieces that
meet in the seam `β (0, N)` of the bicollar `β`, whose half `t ≤ 0` is in the first piece and
whose half `t ≥ 0` is in the second. -/
structure IsSeamCover (o : Orientation I X) (o₁ : Orientation I M₁) (o₂ : Orientation I M₂)
    (oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)) (e₁ : M₁ → X) (e₂ : M₂ → X) (β : ℝ × N → X) :
    Prop where
  preserves₁ : o₁.Preserves o e₁
  preserves₂ : o₂.Preserves o e₂
  contMDiff₁ : ContMDiff I I 1 e₁
  contMDiff₂ : ContMDiff I I 1 e₂
  isClosedEmbedding₁ : IsClosedEmbedding e₁
  isClosedEmbedding₂ : IsClosedEmbedding e₂
  cover : range e₁ ∪ range e₂ = univ
  inter : range e₁ ∩ range e₂ = range fun y : N => β (0, y)
  isOpenEmbedding : IsOpenEmbedding β
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 β
  preserves : oT.Preserves o β
  nonpos : ∀ t y, t ≤ 0 → β (t, y) ∈ range e₁
  nonneg : ∀ t y, 0 ≤ t → β (t, y) ∈ range e₂

namespace IsSeamCover

open OrientedFrameBundle

variable {o : Orientation I X} {o₁ : Orientation I M₁} {o₂ : Orientation I M₂}
  {oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)} {e₁ : M₁ → X} {e₂ : M₂ → X} {β : ℝ × N → X}

/-- A homotopy of the identity of the frames that keeps the frames over each piece and pushes
open neighbourhoods of them into them. -/
theorem exists_collapse [CompactSpace N] [T2Space X]
    (h : IsSeamCover o o₁ o₂ oT e₁ e₂ β) :
    ∃ (U V : Set (OrientedFrameBundle o)) (C : C(OrientedFrameBundle o, OrientedFrameBundle o))
      (K : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy C),
      IsOpen U ∧ IsOpen V ∧ proj ⁻¹' range e₁ ⊆ U ∧ proj ⁻¹' range e₂ ⊆ V ∧
      (∀ τ p, proj p ∈ range e₁ → proj (K (τ, p)) ∈ range e₁) ∧
      (∀ τ p, proj p ∈ range e₂ → proj (K (τ, p)) ∈ range e₂) ∧
      (∀ p ∈ U, proj (C p) ∈ range e₁) ∧ ∀ p ∈ V, proj (C p) ∈ range e₂ := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have hdis : range e₁ ∩ range e₂ = ∅ := h.inter.trans (range_eq_empty _)
    have h₁ : range e₁ = (range e₂)ᶜ :=
      eq_compl_iff_isCompl.2 ⟨disjoint_iff_inter_eq_empty.2 hdis, codisjoint_iff.2 h.cover⟩
    have h₂ : range e₂ = (range e₁)ᶜ := by rw [h₁, compl_compl]
    refine ⟨proj ⁻¹' range e₁, proj ⁻¹' range e₂, ContinuousMap.id _,
      ContinuousMap.Homotopy.refl _, ?_, ?_, subset_rfl, subset_rfl, fun _ _ hp => hp,
      fun _ _ hp => hp, fun _ hp => hp, fun _ hp => hp⟩
    · rw [h₁]
      exact h.isClosedEmbedding₂.isClosed_range.isOpen_compl.preimage proj.continuous
    · rw [h₂]
      exact h.isClosedEmbedding₁.isClosed_range.isOpen_compl.preimage proj.continuous
  obtain ⟨A, -, -⟩ := h.preserves (0, Classical.arbitrary N)
  obtain ⟨C, K, hK0, hK⟩ := OrientedFrameBundle.exists_collapse o h.isOpenEmbedding
    h.isLocalDiffeomorph h.preserves A.finrank_eq
  have hnot₁ : ∀ t y, β (t, y) ∈ range e₁ → t ≤ 0 := fun t y hm => not_lt.1 fun ht => by
    obtain ⟨y', hy'⟩ := h.inter.subset ⟨hm, h.nonneg t y ht.le⟩
    exact ht.ne (congrArg Prod.fst (h.isOpenEmbedding.injective hy'))
  have hnot₂ : ∀ t y, β (t, y) ∈ range e₂ → 0 ≤ t := fun t y hm => not_lt.1 fun ht => by
    obtain ⟨y', hy'⟩ := h.inter.subset ⟨h.nonpos t y ht.le, hm⟩
    exact ht.ne' (congrArg Prod.fst (h.isOpenEmbedding.injective hy'))
  have hCK : ∀ p, C p = K (1, p) := fun p => (K.apply_one p).symm
  let U₀ : Set X := (range e₂ ∩ (β '' (Iio 1 ×ˢ univ))ᶜ)ᶜ
  let V₀ : Set X := (range e₁ ∩ (β '' (Ioi (-1) ×ˢ univ))ᶜ)ᶜ
  have hU₀ : ∀ x ∈ range e₁, x ∈ U₀ := fun x hx hx' => by
    obtain ⟨y, hy⟩ := h.inter.subset ⟨hx, hx'.1⟩
    exact hx'.2 ⟨(0, y), ⟨mem_Iio.2 one_pos, mem_univ y⟩, hy⟩
  have hV₀ : ∀ x ∈ range e₂, x ∈ V₀ := fun x hx hx' => by
    obtain ⟨y, hy⟩ := h.inter.subset ⟨hx'.1, hx⟩
    exact hx'.2 ⟨(0, y), ⟨mem_Ioi.2 neg_one_lt_zero, mem_univ y⟩, hy⟩
  refine ⟨proj ⁻¹' U₀, proj ⁻¹' V₀, C, K, ?_, ?_, fun p hp => hU₀ _ hp, fun p hp => hV₀ _ hp,
    fun τ p hp => ?_, fun τ p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact (h.isClosedEmbedding₂.isClosed_range.inter
      (h.isOpenEmbedding.isOpenMap _ (isOpen_Iio.prod isOpen_univ)).isClosed_compl).isOpen_compl.preimage
        proj.continuous
  · exact (h.isClosedEmbedding₁.isClosed_range.inter
      (h.isOpenEmbedding.isOpenMap _ (isOpen_Ioi.prod isOpen_univ)).isClosed_compl).isOpen_compl.preimage
        proj.continuous
  · by_cases hr : proj p ∈ range β
    · obtain ⟨⟨t, y⟩, hty⟩ := hr
      rw [hK τ p t y hty.symm]
      exact h.nonpos _ _ (seamProfile_nonpos τ.2.1 τ.2.2 (hnot₁ t y (hty ▸ hp)))
    · rwa [hK0 τ p hr]
  · by_cases hr : proj p ∈ range β
    · obtain ⟨⟨t, y⟩, hty⟩ := hr
      rw [hK τ p t y hty.symm]
      exact h.nonneg _ _ (seamProfile_nonneg τ.2.1 τ.2.2 (hnot₂ t y (hty ▸ hp)))
    · rwa [hK0 τ p hr]
  · rw [hCK]
    by_cases hr : proj p ∈ range β
    · obtain ⟨⟨t, y⟩, hty⟩ := hr
      rw [hK 1 p t y hty.symm]
      refine h.nonpos _ _ (seamProfile_one_nonpos (le_of_not_gt fun ht => hp ⟨?_, ?_⟩))
      · exact hty ▸ h.nonneg t y (zero_le_one.trans ht.le)
      · rintro ⟨⟨t', y'⟩, ⟨ht', -⟩, he⟩
        have := congrArg Prod.fst (h.isOpenEmbedding.injective (he.trans hty.symm))
        exact (mem_Iio.1 ht').not_ge (this.ge.trans' ht.le)
    · rw [hK0 1 p hr]
      by_contra hn
      refine hp ⟨((h.cover.symm ▸ mem_univ _ :) : proj p ∈ range e₁ ∪ range e₂).resolve_left hn, ?_⟩
      rintro ⟨w, -, hw⟩
      exact hr ⟨w, hw⟩
  · rw [hCK]
    by_cases hr : proj p ∈ range β
    · obtain ⟨⟨t, y⟩, hty⟩ := hr
      rw [hK 1 p t y hty.symm]
      refine h.nonneg _ _ (seamProfile_one_nonneg (le_of_not_gt fun ht => hp ⟨?_, ?_⟩))
      · exact hty ▸ h.nonpos t y (ht.le.trans (by norm_num))
      · rintro ⟨⟨t', y'⟩, ⟨ht', -⟩, he⟩
        have := congrArg Prod.fst (h.isOpenEmbedding.injective (he.trans hty.symm))
        exact (mem_Ioi.1 ht').not_ge (this.le.trans ht.le)
    · rw [hK0 1 p hr]
      by_contra hn
      refine hp ⟨((h.cover.symm ▸ mem_univ _ :) : proj p ∈ range e₁ ∪ range e₂).resolve_right hn, ?_⟩
      rintro ⟨w, -, hw⟩
      exact hr ⟨w, hw⟩

/-- **Structures equal over the seam come from exactly one structure.** -/
theorem existsUnique_comap [FiniteDimensional ℝ E] [CompactSpace N] [T2Space X]
    (h : IsSeamCover o o₁ o₂ oT e₁ e₂ β) (q₁ : RigidSpinStructure o₁) (q₂ : RigidSpinStructure o₂)
    (hq : ∀ {a a' : OrientedFrameBundle o₁} {b b' : OrientedFrameBundle o₂} (γ : Path a a')
      (δ : Path b b'),
      (∀ t, push h.preserves₁ h.contMDiff₁ (γ t) = push h.preserves₂ h.contMDiff₂ (δ t)) →
        q₁.toFun γ = q₂.toFun δ) :
    ∃! q : RigidSpinStructure o, RigidSpinStructure.comap h.preserves₁ h.contMDiff₁ q = q₁ ∧
      RigidSpinStructure.comap h.preserves₂ h.contMDiff₂ q = q₂ := by
  obtain ⟨U, V, C, K, hUo, hVo, hU₁, hV₂, hK₁, hK₂, hU, hV⟩ := h.exists_collapse
  let P₁ := push h.preserves₁ h.contMDiff₁
  let P₂ := push h.preserves₂ h.contMDiff₂
  have r₁ : range P₁ = proj ⁻¹' range e₁ := range_push _ _
  have r₂ : range P₂ = proj ⁻¹' range e₂ := range_push _ _
  have hcov : range P₁ ∪ range P₂ = univ := by
    rw [r₁, r₂, ← preimage_union, h.cover, preimage_univ]
  obtain ⟨ρ, ⟨h1, h2⟩, huniq⟩ := PathTransport.existsUnique_of_collapse
    (isEmbedding_push _ h.contMDiff₁ h.isClosedEmbedding₁.isEmbedding)
    (isEmbedding_push _ h.contMDiff₂ h.isClosedEmbedding₂.isEmbedding) hcov hUo hVo
    (r₁ ▸ hU₁) (r₂ ▸ hV₂) K
    (fun τ a => r₁.symm ▸ hK₁ τ (P₁ a) ⟨a.1.1, rfl⟩)
    (fun τ b => r₂.symm ▸ hK₂ τ (P₂ b) ⟨b.1.1, rfl⟩)
    (fun x hx => r₁.symm ▸ hU x hx) (fun x hx => r₂.symm ▸ hV x hx)
    q₁.transport q₂.transport fun γ δ e => hq γ δ e
  have hrot : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (hij : i ≠ j),
      ρ.toFun (FundamentalGroup.circleLoop (rotationLoop p i j hij)) = -1 := by
    intro p i j hij
    rcases (hcov.symm ▸ mem_univ p : p ∈ range P₁ ∪ range P₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [← q₁.map_rotationLoop a i j hij, ← RigidSpinStructure.transport_toFun, ← h1]
      exact ρ.toFun_congr _ _ fun t => (DFunLike.congr_fun
        (pushMap_comp_rotationLoop (hf := h.preserves₁) (hc := h.contMDiff₁) (h := rfl) a hij)
          _).symm
    · rw [← q₂.map_rotationLoop b i j hij, ← RigidSpinStructure.transport_toFun, ← h2]
      exact ρ.toFun_congr _ _ fun t => (DFunLike.congr_fun
        (pushMap_comp_rotationLoop (hf := h.preserves₂) (hc := h.contMDiff₂) (h := rfl) b hij)
          _).symm
  refine ⟨RigidSpinStructure.ofTransport ρ hrot, ⟨?_, ?_⟩, fun q hq' => ?_⟩
  · exact RigidSpinStructure.transport_injective h1
  · exact RigidSpinStructure.transport_injective h2
  · refine RigidSpinStructure.transport_injective (huniq _ ⟨?_, ?_⟩)
    · exact congrArg RigidSpinStructure.transport hq'.1
    · exact congrArg RigidSpinStructure.transport hq'.2

variable {oN : Orientation J N}

/-- **Structures equal on adapted frames glue.**  If two structures agree on the frames over the
seam carried from the frames of `N`, there is a structure that pulls back exactly to the first
and, relative to any set of frames that meets the seam only in carried ones, to the second. -/
theorem exists_glue [FiniteDimensional ℝ E] [CompactSpace N] [T2Space X]
    (h : IsSeamCover o o₁ o₂ oT e₁ e₂ β) (q₁ : RigidSpinStructure o₁) (q₂ : RigidSpinStructure o₂)
    (a₁ : C(OrientedFrameBundle oN, OrientedFrameBundle o₁))
    (a₂ : C(OrientedFrameBundle oN, OrientedFrameBundle o₂))
    (ha : ∀ p, push h.preserves₁ h.contMDiff₁ (a₁ p) = push h.preserves₂ h.contMDiff₂ (a₂ p))
    (hproj : ∀ p, e₁ (proj (a₁ p)) = β (0, proj p))
    (hframe : ∀ y : N, ∃ p : OrientedFrameBundle oN, proj p = y)
    (hagree : q₁.transport.comap a₁ = q₂.transport.comap a₂)
    (A₂ : Set (OrientedFrameBundle o₂))
    (hA₂ : ∀ p ∈ A₂, e₂ (proj p) ∈ range e₁ → p ∈ range a₂) :
    ∃ q : RigidSpinStructure o, RigidSpinStructure.comap h.preserves₁ h.contMDiff₁ q = q₁ ∧
      q₂.IsPullback e₂ q A₂ := by
  classical
  let S : Set X := range e₁ ∩ range e₂
  let P₁ := push h.preserves₁ h.contMDiff₁
  let P₂ := push h.preserves₂ h.contMDiff₂
  have hP₁ := isEmbedding_push h.preserves₁ h.contMDiff₁ h.isClosedEmbedding₁.isEmbedding
  have hP₂ := isEmbedding_push h.preserves₂ h.contMDiff₂ h.isClosedEmbedding₂.isEmbedding
  let Z := {p : OrientedFrameBundle o // proj p ∈ S}
  let val : C(Z, OrientedFrameBundle o) := ⟨Subtype.val, continuous_subtype_val⟩
  let l₁ : C(Z, OrientedFrameBundle o₁) :=
    val.liftOfEmbedding hP₁ fun z => mem_range_push _ _ z.1 z.2.1
  let l₂ : C(Z, OrientedFrameBundle o₂) :=
    val.liftOfEmbedding hP₂ fun z => mem_range_push _ _ z.1 z.2.2
  have hl₁ : ∀ z, P₁ (l₁ z) = z.1 := fun z => ContinuousMap.apply_liftOfEmbedding hP₁ val _ z
  have hl₂ : ∀ z, P₂ (l₂ z) = z.1 := fun z => ContinuousMap.apply_liftOfEmbedding hP₂ val _ z
  have hS : ∀ y, β (0, y) ∈ S := fun y => h.inter.symm.subset ⟨y, rfl⟩
  let s : C(N, X) :=
    ⟨fun y => β (0, y), h.isOpenEmbedding.continuous.comp (Continuous.prodMk_right 0)⟩
  have hs : IsEmbedding s := h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight 0)
  let r : C(S, N) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).liftOfEmbedding hs fun x => h.inter.subset x.2
  have hsr : ∀ x, s (r x) = x := fun x =>
    ContinuousMap.apply_liftOfEmbedding hs (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) _ x
  have hmem : ∀ p, proj (P₁ (a₁ p)) ∈ S := fun p => by
    show e₁ (proj (a₁ p)) ∈ S
    rw [hproj p]
    exact hS _
  let a : C(OrientedFrameBundle oN, Z) :=
    ⟨fun p => ⟨P₁ (a₁ p), hmem p⟩, (P₁.continuous.comp a₁.continuous).subtype_mk _⟩
  have hla₁ : ∀ p, l₁ (a p) = a₁ p := fun p => hP₁.injective (hl₁ _)
  have hla₂ : ∀ p, l₂ (a p) = a₂ p := fun p => hP₂.injective ((hl₂ _).trans (ha p))
  let τ₁ := q₁.transport.comap l₁
  let τ₂ := q₂.transport.comap l₂
  have hturn : ∀ (p : OrientedFrameBundle o) (hp : proj p ∈ S) (i j : Fin (finrank ℝ E))
      (hij : i ≠ j),
      τ₁.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).subtypeMk fun _ => hp) =
        τ₂.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).subtypeMk fun _ => hp) := by
    intro p hp i j hij
    obtain ⟨p₁, hp₁⟩ := mem_range_push h.preserves₁ h.contMDiff₁ p hp.1
    obtain ⟨p₂, hp₂⟩ := mem_range_push h.preserves₂ h.contMDiff₂ p hp.2
    have e1 : τ₁.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).subtypeMk
        fun _ => hp) = q₁.transport.toFun (FundamentalGroup.circleLoop (rotationLoop p₁ i j hij)) :=
      q₁.transport.toFun_congr _ _ fun t => hP₁.injective <| (hl₁ _).trans <| by
        subst hp₁
        exact (DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := h.preserves₁)
          (hc := h.contMDiff₁) (h := rfl) p₁ hij) _).symm
    have e2 : τ₂.toFun ((FundamentalGroup.circleLoop (rotationLoop p i j hij)).subtypeMk
        fun _ => hp) = q₂.transport.toFun (FundamentalGroup.circleLoop (rotationLoop p₂ i j hij)) :=
      q₂.transport.toFun_congr _ _ fun t => hP₂.injective <| (hl₂ _).trans <| by
        subst hp₂
        exact (DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := h.preserves₂)
          (hc := h.contMDiff₂) (h := rfl) p₂ hij) _).symm
    rw [e1, e2, RigidSpinStructure.transport_toFun, RigidSpinStructure.transport_toFun,
      q₁.map_rotationLoop, q₂.map_rotationLoop]
  obtain ⟨u, hua, hu⟩ := PathTransport.exists_gauge_of_seam τ₁ τ₂ hturn s hS r hsr
    (fun y => hs.injective (hsr _)) a hproj hframe
    (PathTransport.ext' fun {p p'} γ => by
      show q₁.transport.toFun ((γ.map a.continuous).map l₁.continuous) =
        q₂.transport.toFun ((γ.map a.continuous).map l₂.continuous)
      rw [q₁.transport.toFun_congr _ (γ.map a₁.continuous) fun t => hla₁ (γ t),
        q₂.transport.toFun_congr _ (γ.map a₂.continuous) fun t => hla₂ (γ t)]
      exact congrArg (fun ρ : PathTransport (OrientedFrameBundle oN) ℤˣ => ρ.toFun γ) hagree)
  let k : OrientedFrameBundle o₂ → ℤˣ := fun p =>
    if hp : proj (P₂ p) ∈ S then u ⟨P₂ p, hp⟩ else 1
  obtain ⟨q, ⟨hq₁, hq₂⟩, -⟩ := h.existsUnique_comap q₁ (q₂.gauge k) (by
    intro x x' w w' γ δ he
    have hS₂ : ∀ t, proj (P₂ (δ t)) ∈ S := fun t =>
      ⟨by rw [← he t]; exact ⟨(γ t).1.1, rfl⟩, ⟨(δ t).1.1, rfl⟩⟩
    have hk : ∀ t, k (δ t) = u ⟨P₂ (δ t), hS₂ t⟩ := fun t => dif_pos (hS₂ t)
    have hd : ∀ t, l₂ ⟨P₂ (δ t), hS₂ t⟩ = δ t := fun t => hP₂.injective (hl₂ _)
    have hg : ∀ t, l₁ ⟨P₂ (δ t), hS₂ t⟩ = γ t := fun t => hP₁.injective ((hl₁ _).trans (he t).symm)
    let ε : Path (⟨P₂ (δ 0), hS₂ 0⟩ : Z) ⟨P₂ (δ 1), hS₂ 1⟩ :=
      { toFun := fun t => ⟨P₂ (δ t), hS₂ t⟩
        continuous_toFun := (P₂.continuous.comp δ.continuous).subtype_mk _
        source' := rfl
        target' := rfl }
    have h2 : τ₂.toFun ε = q₂.transport.toFun δ := q₂.transport.toFun_congr _ _ hd
    have h1 : τ₁.toFun ε = q₁.transport.toFun γ := q₁.transport.toFun_congr _ _ hg
    rw [hu, PathTransport.gauge_toFun, h1] at h2
    show q₁.transport.toFun γ = (k w)⁻¹ * q₂.transport.toFun δ * k w'
    have hw : k w = u ⟨P₂ (δ 0), hS₂ 0⟩ := (congrArg k δ.source.symm).trans (hk 0)
    have hw' : k w' = u ⟨P₂ (δ 1), hS₂ 1⟩ := (congrArg k δ.target.symm).trans (hk 1)
    have key : ∀ a b c : ℤˣ, c = a * (a * c * b) * b := fun a b c => by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> simp
    rw [hw, hw', ← h2, Int.units_inv_eq_self]
    exact key _ _ _)
  refine ⟨q, hq₁, (RigidSpinStructure.isPullback_iff h.preserves₂ h.contMDiff₂).2
    ⟨k, fun p hp => ?_, ?_⟩⟩
  · by_cases hp' : proj (P₂ p) ∈ S
    · obtain ⟨p₀, rfl⟩ := hA₂ p hp hp'.1
      simp only [k, dif_pos hp']
      refine (congrArg u ?_).trans (hua p₀)
      exact Subtype.ext (ha p₀).symm
    · exact dif_neg hp'
  · rw [← RigidSpinStructure.transport_comap, hq₂, RigidSpinStructure.transport_gauge,
      PathTransport.gauge_gauge]
    simp only [Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm

/-- **Two gluings differ by marks that fix the prescribed frames.** -/
theorem exists_gauge_of_glue [FiniteDimensional ℝ E] [CompactSpace N] [T2Space X]
    (h : IsSeamCover o o₁ o₂ oT e₁ e₂ β) {q₁ : RigidSpinStructure o₁} {q₂ : RigidSpinStructure o₂}
    {A₁ : Set (OrientedFrameBundle o₁)} {A₂ : Set (OrientedFrameBundle o₂)}
    (hA : ∀ y : N, ∃ p₁ ∈ A₁, ∃ p₂ ∈ A₂, e₁ (proj p₁) = β (0, y) ∧
      push h.preserves₁ h.contMDiff₁ p₁ = push h.preserves₂ h.contMDiff₂ p₂)
    {q q' : RigidSpinStructure o} (hq₁ : q₁.IsPullback e₁ q A₁) (hq₂ : q₂.IsPullback e₂ q A₂)
    (hq₁' : q₁.IsPullback e₁ q' A₁) (hq₂' : q₂.IsPullback e₂ q' A₂) :
    ∃ k : OrientedFrameBundle o → ℤˣ,
      (∀ p ∈ A₁, k (push h.preserves₁ h.contMDiff₁ p) = 1) ∧
      (∀ p ∈ A₂, k (push h.preserves₂ h.contMDiff₂ p) = 1) ∧ q' = q.gauge k := by
  classical
  let P₁ := push h.preserves₁ h.contMDiff₁
  let P₂ := push h.preserves₂ h.contMDiff₂
  obtain ⟨g₁, hg₁, f₁⟩ := (RigidSpinStructure.isPullback_iff h.preserves₁ h.contMDiff₁).1 hq₁
  obtain ⟨g₂, hg₂, f₂⟩ := (RigidSpinStructure.isPullback_iff h.preserves₂ h.contMDiff₂).1 hq₂
  obtain ⟨g₁', hg₁', f₁'⟩ := (RigidSpinStructure.isPullback_iff h.preserves₁ h.contMDiff₁).1 hq₁'
  obtain ⟨g₂', hg₂', f₂'⟩ := (RigidSpinStructure.isPullback_iff h.preserves₂ h.contMDiff₂).1 hq₂'
  have hswap : ∀ {Y : Type (max u v)} [TopologicalSpace Y] {τ τ' : PathTransport Y ℤˣ}
      {g g' : Y → ℤˣ}, τ'.gauge g' = τ.gauge g → τ' = τ.gauge fun x => g x * g' x := by
    intro Y _ τ τ' g g' e
    have := congrArg (fun ρ : PathTransport Y ℤˣ => ρ.gauge g') e
    simp only [PathTransport.gauge_gauge, Int.units_mul_self, PathTransport.gauge_one] at this
    exact this
  have c₁ := hswap (f₁'.symm.trans f₁)
  have c₂ := hswap (f₂'.symm.trans f₂)
  set k₁ := fun p => g₁ p * g₁' p
  set k₂ := fun p => g₂ p * g₂' p
  have hk₁ : ∀ p ∈ A₁, k₁ p = 1 := fun p hp => by simp only [k₁, hg₁ p hp, hg₁' p hp, mul_one]
  have hk₂ : ∀ p ∈ A₂, k₂ p = 1 := fun p hp => by simp only [k₂, hg₂ p hp, hg₂' p hp, mul_one]
  have hP₁ := isEmbedding_push h.preserves₁ h.contMDiff₁ h.isClosedEmbedding₁.isEmbedding
  have hP₂ := isEmbedding_push h.preserves₂ h.contMDiff₂ h.isClosedEmbedding₂.isEmbedding
  have hk : ∀ p₁ p₂, P₁ p₁ = P₂ p₂ → k₁ p₁ = k₂ p₂ := by
    intro p₁ p₂ he
    have hin : proj (P₁ p₁) ∈ range e₁ ∩ range e₂ :=
      ⟨⟨p₁.1.1, rfl⟩, he ▸ (⟨p₂.1.1, rfl⟩ : proj (P₂ p₂) ∈ range e₂)⟩
    obtain ⟨y, hy⟩ := h.inter.subset hin
    obtain ⟨b₁, hb₁, b₂, hb₂, hby, hb⟩ := hA y
    have hpr : proj b₁ = proj p₁ := h.isClosedEmbedding₁.injective (hby.trans hy)
    obtain ⟨δ, hδ⟩ := exists_path_forall_proj_eq b₁ p₁ hpr
    have hmem : ∀ t, P₁ (δ t) ∈ range P₂ := fun t => mem_range_push _ _ _ (by
      show e₁ (proj (δ t)) ∈ range e₂
      rw [hδ, hby]
      exact (h.inter.symm.subset ⟨y, rfl⟩).2)
    let δ' : Path b₂ p₂ :=
      { toFun := fun t => hP₂.toHomeomorph.symm ⟨P₁ (δ t), hmem t⟩
        continuous_toFun := hP₂.toHomeomorph.symm.continuous.comp
          ((P₁.continuous.comp δ.continuous).subtype_mk _)
        source' := by
          refine hP₂.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)
          show P₁ (δ 0) = P₂ b₂
          rw [δ.source]
          exact hb
        target' := by
          refine hP₂.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)
          show P₁ (δ 1) = P₂ p₂
          rw [δ.target]
          exact he }
    have hδ' : ∀ t, P₂ (δ' t) = P₁ (δ t) := fun t =>
      congrArg Subtype.val (hP₂.toHomeomorph.apply_symm_apply ⟨P₁ (δ t), hmem t⟩)
    have e1 := congrArg (fun ρ : PathTransport (OrientedFrameBundle o₁) ℤˣ => ρ.toFun δ) c₁
    have e2 := congrArg (fun ρ : PathTransport (OrientedFrameBundle o₂) ℤˣ => ρ.toFun δ') c₂
    simp only [PathTransport.gauge_toFun] at e1 e2
    have eq' : ∀ ρ : PathTransport (OrientedFrameBundle o) ℤˣ,
        (ρ.comap P₁).toFun δ = (ρ.comap P₂).toFun δ' := fun ρ =>
      ρ.toFun_congr _ _ fun t => (hδ' t).symm
    have e3 : _ = (k₂ b₂)⁻¹ * _ * k₂ p₂ := (eq' q'.transport).trans e2
    rw [e1, hk₁ b₁ hb₁, hk₂ b₂ hb₂, ← eq' q.transport] at e3
    exact mul_left_cancel e3
  let k : OrientedFrameBundle o → ℤˣ := fun x =>
    if hx : x ∈ range P₁ then k₁ hx.choose else if hx' : x ∈ range P₂ then k₂ hx'.choose else 1
  have hkl : ∀ p, k (P₁ p) = k₁ p := fun p => by
    have hx : P₁ p ∈ range P₁ := ⟨p, rfl⟩
    simp only [k, dif_pos hx]
    exact congrArg k₁ (hP₁.injective hx.choose_spec)
  have hkr : ∀ p, k (P₂ p) = k₂ p := fun p => by
    by_cases hx : P₂ p ∈ range P₁
    · simp only [k, dif_pos hx]
      exact hk _ _ hx.choose_spec
    · have hx' : P₂ p ∈ range P₂ := ⟨p, rfl⟩
      simp only [k, dif_neg hx, dif_pos hx']
      exact congrArg k₂ (hP₂.injective hx'.choose_spec)
  refine ⟨k, fun p hp => (hkl p).trans (hk₁ p hp), fun p hp => (hkr p).trans (hk₂ p hp), ?_⟩
  obtain ⟨Q, -, huniq⟩ := h.existsUnique_comap (RigidSpinStructure.comap h.preserves₁ h.contMDiff₁ q')
    (RigidSpinStructure.comap h.preserves₂ h.contMDiff₂ q')
    fun γ δ e => q'.transport.toFun_congr
      (γ.map (push h.preserves₁ h.contMDiff₁).continuous)
      (δ.map (push h.preserves₂ h.contMDiff₂).continuous) e
  refine (huniq q' ⟨rfl, rfl⟩).trans (huniq _ ⟨?_, ?_⟩).symm
  · refine RigidSpinStructure.transport_injective ?_
    rw [RigidSpinStructure.transport_comap, RigidSpinStructure.transport_gauge,
      PathTransport.comap_gauge, show k ∘ P₁ = k₁ from funext hkl]
    exact c₁.symm
  · refine RigidSpinStructure.transport_injective ?_
    rw [RigidSpinStructure.transport_comap, RigidSpinStructure.transport_gauge,
      PathTransport.comap_gauge, show k ∘ P₂ = k₂ from funext hkr]
    exact c₂.symm

end IsSeamCover

end Manifold
