import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Flip
import Canon.Other.Proofs.Lemmas.Manifold.Descent

/-!
# Connected sums exist

The quotient of the two punctured summands by reversal of the radius in the two discs is a smooth
oriented manifold and is their connected sum.
-/

noncomputable section

open Set Metric Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open PuncturedSum

universe u v w

namespace ConnectedSumGlue

variable {n : ℕ} {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M₁ : Type v} {M₂ : Type w}
  [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  (i₁ : EuclideanSpace ℝ (Fin n) → M₁) (i₂ : EuclideanSpace ℝ (Fin n) → M₂)

/-- The identification of the punctured discs. -/
def Glued (a b : puncturedAt I (i₁ 0) ⊕ puncturedAt I (i₂ 0)) : Prop :=
  ∃ v ∈ puncturedUnitBall n, ∃ p q, a = Sum.inl p ∧ b = Sum.inr q ∧
    (p : M₁) = i₁ v ∧ (q : M₂) = i₂ (radiusFlip v)

/-- The glued space. -/
def Space : Type (max v w) := Quot (Glued (I := I) i₁ i₂)

/-- The quotient topology. -/
instance : TopologicalSpace (Space (I := I) i₁ i₂) :=
  inferInstanceAs (TopologicalSpace (Quot (Glued (I := I) i₁ i₂)))

/-- The map of the first punctured summand. -/
def inl (p : puncturedAt I (i₁ 0)) : Space (I := I) i₁ i₂ := Quot.mk _ (Sum.inl p)

/-- The map of the second punctured summand. -/
def inr (q : puncturedAt I (i₂ 0)) : Space (I := I) i₁ i₂ := Quot.mk _ (Sum.inr q)

variable {i₁ i₂} (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
include h₁ h₂ in
/-- The identification is already an equivalence relation up to order. -/
theorem mk_eq_mk_iff {a b : puncturedAt I (i₁ 0) ⊕ puncturedAt I (i₂ 0)} :
    Quot.mk (Glued i₁ i₂) a = Quot.mk _ b ↔ a = b ∨ Glued i₁ i₂ a b ∨ Glued i₁ i₂ b a := by
  refine ⟨fun h => ?_, ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h => exact .inr (.inl h)
    | refl x => exact .inl rfl
    | symm x y h ih =>
      rcases ih with ih | ih | ih
      exacts [.inl ih.symm, .inr (.inr ih), .inr (.inl ih)]
    | trans x y z h h' ih ih' =>
      rcases ih with rfl | ⟨v, hv, p, q, rfl, rfl, hp, hq⟩ | ⟨v, hv, p, q, rfl, rfl, hp, hq⟩
      · exact ih'
      · rcases ih' with rfl | ⟨w, hw, p', q', e, -⟩ | ⟨w, hw, p', q', rfl, e, hp', hq'⟩
        · exact .inr (.inl ⟨v, hv, p, q, rfl, rfl, hp, hq⟩)
        · exact absurd e Sum.inr_ne_inl
        · obtain rfl := Sum.inr_injective e
          have := congrArg radiusFlip (h₂.injective (hq.symm.trans hq'))
          rw [radiusFlip_radiusFlip hv, radiusFlip_radiusFlip hw] at this
          obtain rfl := this
          exact .inl (congrArg Sum.inl (Subtype.ext (hp.trans hp'.symm)))
      · rcases ih' with rfl | ⟨w, hw, p', q', e, rfl, hp', hq'⟩ | ⟨w, hw, p', q', -, e, -⟩
        · exact .inr (.inr ⟨v, hv, p, q, rfl, rfl, hp, hq⟩)
        · obtain rfl := Sum.inl_injective e
          obtain rfl := h₁.injective (hp.symm.trans hp')
          exact .inl (congrArg Sum.inr (Subtype.ext (hq.trans hq'.symm)))
        · exact absurd e Sum.inl_ne_inr
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

include h₁ h₂

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The first punctured summand is not folded. -/
theorem injective_inl : Injective (inl (I := I) i₁ i₂) := fun a b h => by
  rcases (mk_eq_mk_iff h₁ h₂).1 h with h | ⟨v, -, p, q, -, e, -⟩ | ⟨v, -, p, q, -, e, -⟩
  exacts [Sum.inl_injective h, absurd e Sum.inl_ne_inr, absurd e Sum.inl_ne_inr]

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The second punctured summand is not folded. -/
theorem injective_inr : Injective (inr (I := I) i₁ i₂) := fun a b h => by
  rcases (mk_eq_mk_iff h₁ h₂).1 h with h | ⟨v, -, p, q, e, -⟩ | ⟨v, -, p, q, e, -⟩
  exacts [Sum.inr_injective h, absurd e Sum.inr_ne_inl, absurd e Sum.inr_ne_inl]

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The two summands meet exactly along the punctured discs. -/
theorem inl_eq_inr_iff {p : puncturedAt I (i₁ 0)} {q : puncturedAt I (i₂ 0)} :
    inl i₁ i₂ p = inr i₁ i₂ q ↔
      ∃ v ∈ puncturedUnitBall n, (p : M₁) = i₁ v ∧ (q : M₂) = i₂ (radiusFlip v) := by
  refine ⟨fun h => ?_, fun ⟨v, hv, hp, hq⟩ => Quot.sound ⟨v, hv, p, q, rfl, rfl, hp, hq⟩⟩
  rcases (mk_eq_mk_iff h₁ h₂).1 h with h | ⟨v, hv, p', q', e₁, e₂, hp, hq⟩ | ⟨v, -, p', q', e, -⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain rfl := Sum.inl_injective e₁
    obtain rfl := Sum.inr_injective e₂
    exact ⟨v, hv, hp, hq⟩
  · exact absurd e Sum.inr_ne_inl

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The first map is open. -/
theorem isOpen_image_inl {U : Set (puncturedAt I (i₁ 0))} (hU : IsOpen U) :
    IsOpen (inl i₁ i₂ '' U) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · show IsOpen (inl i₁ i₂ ⁻¹' (inl i₁ i₂ '' U))
    rwa [(injective_inl h₁ h₂).preimage_image]
  · show IsOpen (inr i₁ i₂ ⁻¹' (inl i₁ i₂ '' U))
    have hU' : IsOpen (i₁ ⁻¹' (Subtype.val '' U)) :=
      ((puncturedAt I (i₁ 0)).isOpenEmbedding'.isOpenMap U hU).preimage h₁.continuous
    have hS : IsOpen (puncturedUnitBall n ∩ radiusFlip ⁻¹' (i₁ ⁻¹' (Subtype.val '' U))) :=
      contDiffOn_radiusFlip.continuousOn.isOpen_inter_preimage (isOpen_puncturedUnitBall n) hU'
    convert (h₂.isOpenMap _ hS).preimage continuous_subtype_val using 1
    ext q
    constructor
    · rintro ⟨p, hp, e⟩
      obtain ⟨v, hv, hp', hq⟩ := (inl_eq_inr_iff h₁ h₂).1 e
      exact ⟨radiusFlip v, ⟨radiusFlip_mem hv, p, hp, by rw [radiusFlip_radiusFlip hv, hp']⟩,
        hq.symm⟩
    · rintro ⟨w, ⟨hw, p, hp, e⟩, hq⟩
      exact ⟨p, hp, (inl_eq_inr_iff h₁ h₂).2
        ⟨radiusFlip w, radiusFlip_mem hw, e, by rw [radiusFlip_radiusFlip hw, hq]⟩⟩

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The second map is open. -/
theorem isOpen_image_inr {U : Set (puncturedAt I (i₂ 0))} (hU : IsOpen U) :
    IsOpen (inr i₁ i₂ '' U) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · show IsOpen (inl i₁ i₂ ⁻¹' (inr i₁ i₂ '' U))
    have hU' : IsOpen (i₂ ⁻¹' (Subtype.val '' U)) :=
      ((puncturedAt I (i₂ 0)).isOpenEmbedding'.isOpenMap U hU).preimage h₂.continuous
    have hS : IsOpen (puncturedUnitBall n ∩ radiusFlip ⁻¹' (i₂ ⁻¹' (Subtype.val '' U))) :=
      contDiffOn_radiusFlip.continuousOn.isOpen_inter_preimage (isOpen_puncturedUnitBall n) hU'
    convert (h₁.isOpenMap _ hS).preimage continuous_subtype_val using 1
    ext p
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨v, hv, hp, hq'⟩ := (inl_eq_inr_iff h₁ h₂).1 e.symm
      exact ⟨v, ⟨hv, q, hq, hq'⟩, hp.symm⟩
    · rintro ⟨v, ⟨hv, q, hq, e⟩, hp⟩
      exact ⟨q, hq, ((inl_eq_inr_iff h₁ h₂).2 ⟨v, hv, hp.symm, e⟩).symm⟩
  · show IsOpen (inr i₁ i₂ ⁻¹' (inr i₁ i₂ '' U))
    rwa [(injective_inr h₁ h₂).preimage_image]

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The first punctured summand is open in the glued space. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (inl (I := I) i₁ i₂) :=
  .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inl)
    (injective_inl h₁ h₂) fun _ hU => isOpen_image_inl h₁ h₂ hU

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The second punctured summand is open in the glued space. -/
theorem isOpenEmbedding_inr : IsOpenEmbedding (inr (I := I) i₁ i₂) :=
  .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inr)
    (injective_inr h₁ h₂) fun _ hU => isOpen_image_inr h₁ h₂ hU

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The quotient map is a local homeomorphism. -/
theorem isLocalHomeomorph_sumElim :
    IsLocalHomeomorph (Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro (p | q)
  · refine ⟨range Sum.inl, IsOpenEmbedding.inl.isOpen_range.mem_nhds (mem_range_self p), ?_⟩
    have e : (range Sum.inl).domRestrict (Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)) =
        inl i₁ i₂ ∘ IsOpenEmbedding.inl.isEmbedding.toHomeomorph.symm := by
      funext x
      obtain ⟨x, y, rfl⟩ := x
      simp [IsEmbedding.toHomeomorph_symm_apply]
    rw [e]
    exact (isOpenEmbedding_inl h₁ h₂).comp (Homeomorph.isOpenEmbedding _)
  · refine ⟨range Sum.inr, IsOpenEmbedding.inr.isOpen_range.mem_nhds (mem_range_self q), ?_⟩
    have e : (range Sum.inr).domRestrict (Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)) =
        inr i₁ i₂ ∘ IsOpenEmbedding.inr.isEmbedding.toHomeomorph.symm := by
      funext x
      obtain ⟨x, y, rfl⟩ := x
      simp [IsEmbedding.toHomeomorph_symm_apply]
    rw [e]
    exact (isOpenEmbedding_inr h₁ h₂).comp (Homeomorph.isOpenEmbedding _)

omit h₁ h₂ [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The quotient map is onto. -/
theorem surjective_sumElim : Surjective (Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)) := fun z =>
  z.inductionOn fun a => ⟨a, by cases a <;> rfl⟩

variable (hd₁ : IsLocalDiffeomorph (𝓡 n) I ∞ i₁) (hd₂ : IsLocalDiffeomorph (𝓡 n) I ∞ i₂)
include hd₁ hd₂

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The transition from the second punctured summand to the first. -/
theorem exists_transition {p : puncturedAt I (i₁ 0)} {q : puncturedAt I (i₂ 0)}
    (e : inl i₁ i₂ p = inr i₁ i₂ q) :
    ∃ g : puncturedAt I (i₂ 0) → puncturedAt I (i₁ 0), IsLocalDiffeomorphAt I I ∞ g q ∧ g q = p ∧
      inl i₁ i₂ ∘ g =ᶠ[𝓝 q] inr i₁ i₂ ∧
      ∃ (w : EuclideanSpace ℝ (Fin n)) (l : M₂ → EuclideanSpace ℝ (Fin n)),
        w ∈ puncturedUnitBall n ∧ i₂ w = (q : M₂) ∧ l q = w ∧
        IsLocalDiffeomorphAt I (𝓡 n) ∞ l (q : M₂) ∧ i₂ ∘ l =ᶠ[𝓝 (q : M₂)] id ∧
        Subtype.val ∘ g =ᶠ[𝓝 q] i₁ ∘ radiusFlip ∘ l ∘ Subtype.val := by
  obtain ⟨v, hv, hp, hq⟩ := (inl_eq_inr_iff h₁ h₂).1 e
  set w := radiusFlip v
  have hw : w ∈ puncturedUnitBall n := radiusFlip_mem hv
  let l : M₂ → EuclideanSpace ℝ (Fin n) := (hd₂ w).localInverse
  have hlw : l (q : M₂) = w := by
    rw [hq]; exact (hd₂ w).localInverse_left_inv (hd₂ w).localInverse_mem_target
  have hl : IsLocalDiffeomorphAt I (𝓡 n) ∞ l (q : M₂) := by
    rw [hq]; exact (hd₂ w).localInverse_isLocalDiffeomorphAt
  have hright : i₂ ∘ l =ᶠ[𝓝 (q : M₂)] id := by
    rw [hq]; exact (hd₂ w).localInverse_eventuallyEq_right
  have hF : IsLocalDiffeomorphAt I I ∞ (i₁ ∘ radiusFlip ∘ l ∘ Subtype.val) q := by
    have h1 : IsLocalDiffeomorphAt I (𝓡 n) ∞ (l ∘ Subtype.val) q :=
      ((puncturedAt I (i₂ 0)).isLocalDiffeomorph_val q).comp (K := 𝓡 n)
        (P := EuclideanSpace ℝ (Fin n)) hl
    have h2 : IsLocalDiffeomorphAt I (𝓡 n) ∞ (radiusFlip ∘ l ∘ Subtype.val) q :=
      h1.comp (K := 𝓡 n) (P := EuclideanSpace ℝ (Fin n))
        (by simpa [hlw] using isLocalDiffeomorphAt_radiusFlip hw)
    exact h2.comp (K := I) (P := M₁) (hd₁ _)
  obtain ⟨g, hg, hgq, hgF⟩ := (puncturedAt I (i₁ 0)).exists_isLocalDiffeomorphAt_lift hF (u := p)
    (by simp [comp_def, hlw, w, radiusFlip_radiusFlip hv, hp])
  refine ⟨g, hg, hgq, ?_, w, l, hw, hq.symm, hlw, hl, hright, hgF⟩
  have hc : ∀ᶠ z : puncturedAt I (i₂ 0) in 𝓝 q, l (z : M₂) ∈ puncturedUnitBall n :=
    (hl.contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt).preimage_mem_nhds
      ((isOpen_puncturedUnitBall n).mem_nhds
        (show l (q : M₂) ∈ puncturedUnitBall n by rw [hlw]; exact hw))
  filter_upwards [hc, continuous_subtype_val.continuousAt.eventually hright, hgF]
    with z hz hz₂ hz₁
  refine (inl_eq_inr_iff h₁ h₂).2 ⟨radiusFlip (l z), radiusFlip_mem hz, hz₁, ?_⟩
  rw [radiusFlip_radiusFlip hz]
  exact hz₂.symm

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- The changes between the two summands are smooth. -/
theorem hasSmoothLifts_sumElim :
    HasSmoothLifts I ∞ (Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)) :=
  (injective_inl h₁ h₂).hasSmoothLifts.sumElim (injective_inr h₁ h₂).hasSmoothLifts
    fun b a e => by
      obtain ⟨g, hg, hgb, hge, -⟩ := exists_transition h₁ h₂ hd₁ hd₂ e.symm
      exact ⟨g, hg, hgb, hge⟩

end ConnectedSumGlue

/-- Orientations of two pieces that cover a manifold glue if the transitions preserve them. -/
theorem exists_orientation_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A B X : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    (oA : ManifoldOrientation I A) (oB : ManifoldOrientation I B) {f₁ : A → X} {f₂ : B → X}
    (hl₁ : IsLocalDiffeomorph I I ∞ f₁) (hl₂ : IsLocalDiffeomorph I I ∞ f₂)
    (hi₁ : Injective f₁) (hi₂ : Injective f₂) (hcov : range f₁ ∪ range f₂ = univ)
    (hg : ∀ p q, f₁ p = f₂ q → ∃ g : B → A, MDifferentiableAt I I g q ∧ g q = p ∧
      f₁ ∘ g =ᶠ[𝓝 q] f₂ ∧ PreservesOrientationAt oB oA g q) :
    ∃ o : ManifoldOrientation I X,
      IsOrientationPreserving oA o f₁ ∧ IsOrientationPreserving oB o f₂ := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hex : ∀ z, ∃ r : Orientation ℝ E (Fin (finrank ℝ E)),
      (∀ p, f₁ p = z → PreservesOrientation (differential I I f₁ p).toLinearMap (oA.orient p) r) ∧
      ∀ q, f₂ q = z → PreservesOrientation (differential I I f₂ q).toLinearMap (oB.orient q) r := by
    intro z
    by_cases hz : z ∈ range f₁
    · obtain ⟨p, rfl⟩ := hz
      have hp := preservesOrientation_push (LinearEquiv.ofBijective
        (differential I I f₁ p).toLinearMap (bijective_differential (hl₁ p) hn)) (oA.orient p)
      refine ⟨pushOrientation (LinearEquiv.ofBijective (differential I I f₁ p).toLinearMap
        (bijective_differential (hl₁ p) hn)) (oA.orient p), fun p' hp' => ?_, fun q hq => ?_⟩
      · obtain rfl := hi₁ hp'
        exact hp
      · obtain ⟨g, hgd, hgq, hge, hgo⟩ := hg p q hq.symm
        have hd : differential I I f₂ q =
            (differential I I f₁ (g q)).comp (differential I I g q) := by
          rw [← differential_comp ((hl₁ _).mdifferentiableAt hn) hgd]
          exact hge.mfderiv_eq.symm
        rw [hd]
        subst hgq
        exact PreservesOrientation.comp hgo hp
    · obtain ⟨q, rfl⟩ := (hcov.ge (mem_univ z)).resolve_left hz
      refine ⟨pushOrientation (LinearEquiv.ofBijective (differential I I f₂ q).toLinearMap
        (bijective_differential (hl₂ q) hn)) (oB.orient q),
        fun p hp => absurd ⟨p, hp⟩ hz, fun q' hq' => ?_⟩
      obtain rfl := hi₂ hq'
      exact preservesOrientation_push (LinearEquiv.ofBijective
        (differential I I f₂ q').toLinearMap (bijective_differential (hl₂ q') hn)) (oB.orient q')
  choose P hP₁ hP₂ using hex
  refine ⟨⟨P, fun z => ?_⟩, fun p => hP₁ _ p rfl, fun q => hP₂ _ q rfl⟩
  rcases hcov.ge (mem_univ z) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact oA.eventually_preserves_of_map P ((hl₁ p).contMDiffAt.of_le (by simp))
      (hl₁.isOpenMap.nhds_le p) (.of_forall fun y => hP₁ _ y rfl)
  · exact oB.eventually_preserves_of_map P ((hl₂ q).contMDiffAt.of_le (by simp))
      (hl₂.isOpenMap.nhds_le q) (.of_forall fun y => hP₂ _ y rfl)

open ConnectedSumGlue

variable {m : ℕ} {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M₁ : Type v} {M₂ : Type w}
  [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {o₁ : ManifoldOrientation I M₁} {o₂ : ManifoldOrientation I M₂}

/-- The transition of a connected sum preserves orientation. -/
theorem preservesOrientationAt_transition {i₁ : V m → M₁} {i₂ : V m → M₂}
    (h₁ : IsOrientedDisc o₁ i₁) (h₂ : IsOrientedDisc (-o₂) i₂) {w : V m}
    (hw : w ∈ puncturedUnitBall (m + 1)) {l : M₂ → V m} (hlw : l (i₂ w) = w)
    (hl : IsLocalDiffeomorphAt I (𝓡 (m + 1)) ∞ l (i₂ w))
    (hr : i₂ ∘ l =ᶠ[𝓝 (i₂ w)] id) :
    PreservesOrientationAt o₂ o₁ (i₁ ∘ radiusFlip ∘ l) (i₂ w) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hl' : PreservesOrientationAt (-o₂) (standardOrientation (m + 1)) l (i₂ w) :=
    PreservesOrientationAt.of_comp_left (o'' := -o₂) (g := i₂)
      (by simpa [hlw] using h₂.preservesOrientationAt w)
      ((preservesOrientationAt_id _).congr hr)
      ((h₂.isLocalDiffeomorph _).mdifferentiableAt hn) (hl.mdifferentiableAt hn)
  have hf : PreservesOrientationAt (-standardOrientation (m + 1)) (standardOrientation (m + 1))
      radiusFlip w :=
    preservesOrientationAt_neg_left_iff.2 (preservesOrientationAt_radiusFlip hw)
  have hfl : PreservesOrientationAt o₂ (standardOrientation (m + 1)) (radiusFlip ∘ l) (i₂ w) :=
    PreservesOrientationAt.comp (o' := -standardOrientation (m + 1))
      (by simpa [hlw] using hf) (preservesOrientationAt_neg_left_iff.1 hl')
      (by simpa [hlw] using (isLocalDiffeomorphAt_radiusFlip hw).mdifferentiableAt hn)
      (hl.mdifferentiableAt hn)
  exact PreservesOrientationAt.comp (h₁.preservesOrientationAt _) hfl
    ((h₁.isLocalDiffeomorph _).mdifferentiableAt hn)
    ((by simpa [hlw] using (isLocalDiffeomorphAt_radiusFlip hw).mdifferentiableAt hn :
      MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) radiusFlip (l (i₂ w))).comp _
        (hl.mdifferentiableAt hn))

/-- Two discs of oriented manifolds of positive dimension give a connected sum. -/
theorem exists_isOrientedConnectedSumBy {i₁ : V m → M₁} {i₂ : V m → M₂}
    (h₁ : IsOrientedDisc o₁ i₁) (h₂ : IsOrientedDisc (-o₂) i₂) :
    ∃ (X : Type (max v w)) (_ : TopologicalSpace X) (_ : ChartedSpace H X)
      (_ : IsManifold I ∞ X) (o : ManifoldOrientation I X) (ψ₁ : puncturedAt I (i₁ 0) → X)
      (ψ₂ : puncturedAt I (i₂ 0) → X), IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂ := by
  have e₁ := h₁.isOpenEmbedding
  have e₂ := h₂.isOpenEmbedding
  have hd₁ := h₁.isLocalDiffeomorph
  have hd₂ := h₂.isLocalDiffeomorph
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let f := Sum.elim (inl (I := I) i₁ i₂) (inr i₁ i₂)
  have hf := isLocalHomeomorph_sumElim (I := I) e₁ e₂
  have hs := surjective_sumElim (I := I) (i₁ := i₁) (i₂ := i₂)
  let : ChartedSpace H (Space (I := I) i₁ i₂) := hf.chartedSpace hs
  have hman := (hasSmoothLifts_sumElim e₁ e₂ hd₁ hd₂).isManifold hf hs
  have hloc : IsLocalDiffeomorph I I ∞ f :=
    (hasSmoothLifts_sumElim e₁ e₂ hd₁ hd₂).isLocalDiffeomorph hf hs
  have hl₁ : IsLocalDiffeomorph I I ∞ (inl (I := I) i₁ i₂) := fun p =>
    (isLocalDiffeomorph_inl p).comp (K := I) (P := Space (I := I) i₁ i₂) (g := f) (hloc (Sum.inl p))
  have hl₂ : IsLocalDiffeomorph I I ∞ (inr (I := I) i₁ i₂) := fun q =>
    (isLocalDiffeomorph_inr q).comp (K := I) (P := Space (I := I) i₁ i₂) (g := f) (hloc (Sum.inr q))
  let O₁ := o₁.restrict (puncturedAt I (i₁ 0))
  let O₂ := o₂.restrict (puncturedAt I (i₂ 0))
  have hcov : range (inl (I := I) i₁ i₂) ∪ range (inr i₁ i₂) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨a, rfl⟩ := hs z
    rcases a with p | q
    exacts [.inl ⟨p, rfl⟩, .inr ⟨q, rfl⟩]
  obtain ⟨o, hP₁, hP₂⟩ := exists_orientation_of_cover O₁ O₂ hl₁ hl₂ (injective_inl e₁ e₂)
    (injective_inr e₁ e₂) hcov fun p q hp => by
      obtain ⟨g, hg, hgq, hge, w, l, hw, hwq, hlw, hl, hr, hgF⟩ :=
        exists_transition e₁ e₂ hd₁ hd₂ hp
      refine ⟨g, hg.mdifferentiableAt hn, hgq, hge, ?_⟩
      rw [← hwq] at hl hr hlw
      have hT := preservesOrientationAt_transition h₁ h₂ hw hlw hl hr
      rw [hwq] at hl hlw hT
      have hF : MDifferentiableAt I I (i₁ ∘ radiusFlip ∘ l) (q : M₂) :=
        (((hd₁ _).mdifferentiableAt hn).comp _
          ((by simpa [hlw] using (isLocalDiffeomorphAt_radiusFlip hw).mdifferentiableAt hn :
            MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) radiusFlip (l q)).comp _
              (hl.mdifferentiableAt hn)) :)
      exact PreservesOrientationAt.of_comp_left (o'' := o₁) (g := Subtype.val)
        (o₁.isOrientationPreserving_restrict _ (g q))
        ((PreservesOrientationAt.comp (f := (Subtype.val : puncturedAt I (i₂ 0) → M₂)) hT
          (o₂.isOrientationPreserving_restrict _ q) hF
          (((puncturedAt I (i₂ 0)).isLocalDiffeomorph_val q).mdifferentiableAt hn)).congr hgF)
        (((puncturedAt I (i₁ 0)).isLocalDiffeomorph_val _).mdifferentiableAt hn)
        (hg.mdifferentiableAt hn)
  refine ⟨Space (I := I) i₁ i₂, inferInstance, inferInstance, hman, o, inl i₁ i₂, inr i₁ i₂,
    { disc₁ := h₁
      disc₂ := h₂
      isLocalDiffeomorph₁ := hl₁
      isLocalDiffeomorph₂ := hl₂
      injective₁ := injective_inl e₁ e₂
      injective₂ := injective_inr e₁ e₂
      orientation₁ := hP₁
      orientation₂ := hP₂
      cover := hcov
      eq_iff := fun p q => (inl_eq_inr_iff e₁ e₂).trans
        (exists_radiusFlip_iff (P := fun a b => (p : M₁) = i₁ a ∧ (q : M₂) = i₂ b)).symm }⟩

/-- Connected oriented manifolds of positive dimension with interior points have a connected
sum. -/
theorem exists_isOrientedConnectedSum (o₁ : ManifoldOrientation I M₁)
    (o₂ : ManifoldOrientation I M₂) [ConnectedSpace M₁] [ConnectedSpace M₂] {x₁ : M₁} {x₂ : M₂}
    (hx₁ : I.IsInteriorPoint x₁) (hx₂ : I.IsInteriorPoint x₂) :
    ∃ (X : Type (max v w)) (_ : TopologicalSpace X) (_ : ChartedSpace H X)
      (_ : IsManifold I ∞ X) (o : ManifoldOrientation I X), IsOrientedConnectedSum o₁ o₂ o := by
  obtain ⟨i₁, h₁, -⟩ := exists_isOrientedDisc o₁ hx₁
  obtain ⟨i₂, h₂, -⟩ := exists_isOrientedDisc (-o₂) hx₂
  obtain ⟨X, t, c, hm, o, ψ₁, ψ₂, h⟩ := exists_isOrientedConnectedSumBy h₁ h₂
  exact ⟨X, t, c, hm, o, inferInstance, inferInstance, i₁, i₂, ψ₁, ψ₂, h⟩

end Canon
