/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarHomotopy
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CollarGerm
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Changing a collar along framed curves

Two collars of the same face of a manifold run along the same framed curves that end on this face.
Then an isotopy that keeps these curves, with their framing, carries one collar to the other.

## Main results

* `Supplements.GraphHQFT.exists_collar_carriesAt`: a collar along framed curves.
* `Supplements.GraphHQFT.exists_collar_change`: the isotopy.
-/

open Set Topology Filter Function Manifold StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J' : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] {f : N → Set F} {V : X → Set E}

/-- A collar that runs along the curves near the face does so everywhere if it is cut down. -/
theorem carriesAt_shrunkCollar {c : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ c) {δ : ℝ} (hδ : 0 < δ)
    (hcV : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < δ →
      CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c p) (p : EuclideanHalfSpace 1 × N) :
    CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V (shrunkCollar c δ) p := by
  let S : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun p => (halfLineMap (SmoothReparam.shrink δ) p.1, p.2)
  have hS : ∀ p, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ S p :=
    isLocalDiffeomorph_prodMap_halfLineMap (J := J) (N := N) (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (SmoothReparam.shrink_zero hδ)
  have hB : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
      fun q : EuclideanHalfSpace 1 × N => SmoothReparam.shrink δ (halfLineCoord q.1) :=
    (SmoothReparam.contDiff_shrink δ).contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)
  refine CarriesAt.comp (f := S) (hcV (S p) (halfLineCoord_halfLineMap_shrink_lt hδ p.1))
    (carriesAt_of_snd ((hS p).mdifferentiableAt (by simp)) (fun _ => rfl) (fun q =>
      halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hδ (halfLineCoord_nonneg q.1)))
        fun v _ => ?_)
    ((hS p).mdifferentiableAt (by simp)) ((hc _).mdifferentiableAt (by simp))
  refine (mfderiv_level ((hB p).mdifferentiableAt (by simp)) v).trans ?_
  exact DFunLike.congr_fun (mfderiv_const (I := J) (I' := 𝓘(ℝ))
    (c := SmoothReparam.shrink δ (halfLineCoord p.1)) (x := p.2)) v

variable [CompactSpace N]

/-- A collar that runs along the curves near the face agrees there with one that does so
everywhere. -/
theorem exists_collar_carriesAt {c : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ c) (hci : Injective c)
    (hcV : ∀ y, ∀ᶠ p in 𝓝 (halfLineMk 0, y), CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c p) :
    ∃ (c' : EuclideanHalfSpace 1 × N → X) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ c' ∧ Injective c' ∧
      (∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c' p) ∧
      ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → c' p = c p := by
  let O : Set (EuclideanHalfSpace 1 × N) :=
    {p | CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c p}
  have hO : interior O ⊆ O := interior_subset
  obtain ⟨δ, hδ, h⟩ := exists_forall_halfLineCoord_lt_mem (O := interior O) isOpen_interior
    fun y => mem_interior_iff_mem_nhds.2 (hcV y)
  exact ⟨shrunkCollar c δ, δ / 4, by positivity, isLocalDiffeomorph_shrunkCollar hc hδ,
    injective_shrunkCollar hci hδ, carriesAt_shrunkCollar hc hδ fun p hp => hO (h p hp),
    fun p hp => shrunkCollar_of_lt hδ hp⟩

variable [T2Space X]

/-- A map of a collar that carries the vectors along the levels, spread over the manifold, keeps the
framed curves. -/
theorem carriesAt_collarMap {d : EuclideanHalfSpace 1 × N → X}
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ d) (hdi : Injective d)
    (hdV : ∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V d p)
    {Θ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)} {R : ℝ}
    (hΘ : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → Θ q = q)
    (hΘf : ∀ p, CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) Θ p) (w : X) :
    CarriesAt J' J' V V (collarMap d Θ) w := by
  have hs : ContMDiff J' J' ∞ (collarMap d Θ) := contMDiff_collarMap hd hdi Θ.contMDiff hΘ
  by_cases hw : w ∈ range d
  · obtain ⟨q, rfl⟩ := hw
    refine CarriesAt.of_comp_left (f := d) (F := levelwise f) ?_ (hdV q)
      ((hd q).mdifferentiableAt (by simp)) ((hs _).mdifferentiableAt (by simp))
    refine (CarriesAt.comp (f := Θ) (hdV (Θ q)) (hΘf q) (Θ.mdifferentiable (by simp) q)
      ((hd _).mdifferentiableAt (by simp))).congr ?_
    exact Eventually.of_forall fun q => collarMap_apply hdi Θ q
  · refine carriesAt_id.congr ?_
    filter_upwards [(isClosed_image_halfLineCoord_le hd.contMDiff.continuous
      R).isOpen_compl.mem_nhds fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with w' hw'
    exact collarMap_of_notMem_image hdi hΘ hw'

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] [IsManifold J' 1 X]

/-- **One collar is carried to another along framed curves.**  The diffeomorphism is the end of an
isotopy that fixes the face and moves only points off a given closed set. -/
theorem exists_collar_change {c c' : EuclideanHalfSpace 1 × N → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ c) (hci : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ c') (hci' : Injective c')
    (h0 : ∀ y, c (halfLineMk 0, y) = c' (halfLineMk 0, y))
    (hcV : ∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c p)
    (hcV' : ∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V c' p)
    {K : Set X} (hK : IsClosed K) (h0K : ∀ y, c' (halfLineMk 0, y) ∉ K) :
    ∃ (Φ : X ≃ₘ^∞⟮J', J'⟯ X) (ε : ℝ) (T : C(unitInterval × X, X)), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      (∀ (oX : Orientation J' X) (oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)),
        oP.Preserves oX c' → oX.Preserves oX Φ) ∧
      (∀ w, T (0, w) = w) ∧ (∀ w, T (1, w) = Φ w) ∧
      (∀ t, Injective fun w => T (t, w)) ∧
      (∀ t y, T (t, c' (halfLineMk 0, y)) = c' (halfLineMk 0, y)) ∧
      (∃ L : Set X, IsClosed L ∧ L ⊆ range c' ∧ Disjoint L K ∧ ∀ t, ∀ w ∉ L, T (t, w) = w) ∧
      ∀ t w, CarriesAt J' J' V V (fun w => T (t, w)) w := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl J' X ∞, 1, ⟨Prod.snd, continuous_snd⟩, one_pos,
      fun p => (hN.false p.2).elim, fun oX _ _ => Orientation.Preserves.id oX, fun _ => rfl,
      fun _ => rfl, fun _ => injective_id, fun _ _ => rfl, ⟨∅, isClosed_empty, empty_subset _,
        disjoint_bot_left, fun _ _ _ => rfl⟩, fun _ _ => carriesAt_id⟩
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hc'.contMDiff.continuous) h0K
  set d := shrunkCollar c' δ
  have hd := isLocalDiffeomorph_shrunkCollar hc' hδ
  have hdi := injective_shrunkCollar hci' hδ
  have hdV := carriesAt_shrunkCollar hc' hδ fun p _ => hcV' p
  have hd0 : ∀ y, d (halfLineMk 0, y) = c' (halfLineMk 0, y) := fun y => by
    refine shrunkCollar_of_lt hδ ?_
    show halfLineCoord (halfLineMk 0) < δ / 4
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    positivity
  have hcd : ∀ y, c (halfLineMk 0, y) = d (halfLineMk 0, y) := fun y => (h0 y).trans (hd0 y).symm
  have hdK : ∀ p, d p ∉ K := fun p => hδK _ (halfLineCoord_halfLineMap_shrink_lt hδ p.1)
  -- the germ `d⁻¹ ∘ c` and its inverse
  set g := fun p => invFun d (c p)
  set h := fun q => invFun c (d q)
  set U := c ⁻¹' range d
  set U' := d ⁻¹' range c
  have hUo : IsOpen U := hd.isOpen_range.preimage hc.contMDiff.continuous
  have hUo' : IsOpen U' := hc.isOpen_range.preimage hd.contMDiff.continuous
  have hgs : ∀ p ∈ U, d (g p) = c p := fun p hp => invFun_eq hp
  have hhs : ∀ q ∈ U', c (h q) = d q := fun q hq => invFun_eq hq
  have hU0 : ∀ x, (halfLineMk 0, x) ∈ U := fun x => ⟨_, (hcd x).symm⟩
  have hU0' : ∀ x, (halfLineMk 0, x) ∈ U' := fun x => ⟨_, hcd x⟩
  have hgloc : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p :=
    fun p hp => isLocalDiffeomorphAt_of_comp_left hdi (hd (g p))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p)
        ((hUo.eventually_mem hp).mono fun p' hp' => (hgs p' hp').symm))
  have hhloc : ∀ q ∈ U', IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q :=
    fun q hq => isLocalDiffeomorphAt_of_comp_left hci (hc (h q))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hd q)
        ((hUo'.eventually_mem hq).mono fun q' hq' => (hhs q' hq').symm))
  have hcarry : ∀ {a b : EuclideanHalfSpace 1 × N → X} {g : EuclideanHalfSpace 1 × N →
      EuclideanHalfSpace 1 × N} {U : Set (EuclideanHalfSpace 1 × N)}, IsOpen U →
      IsLocalDiffeomorph ((𝓡∂ 1).prod J) J' ∞ b → (∀ p ∈ U, b (g p) = a p) →
      (∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p) →
      (∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V a p) →
      (∀ p, CarriesAt ((𝓡∂ 1).prod J) J' (levelwise f) V b p) → ∀ p ∈ U,
        CarriesAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (levelwise f) (levelwise f) g p := by
    intro a b g U hU hb hg hgl ha hbV p hp
    refine CarriesAt.of_comp_right (h := b) (F'' := V) ((ha p).congr ?_) (hbV _)
      ((hgl p hp).mdifferentiableAt (by simp)) ((hb _).mdifferentiableAt (by simp))
      ((hb (g p)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact (hU.eventually_mem hp).mono hg
  obtain ⟨Γ, Γ', ε, R, hε, hΓ, hΓ', hnear, hΓf⟩ := exists_isCollarIsotopy_carries hUo hUo' hU0 hU0'
    (fun p hp => hci ((hhs _ ⟨p, (hgs p hp).symm⟩).trans (hgs p hp)))
    (fun q hq => hdi ((hgs _ ⟨q, (hhs q hq).symm⟩).trans (hhs q hq))) hgloc hhloc
    (fun x => hdi ((hgs _ (hU0 x)).trans (hcd x))) (hcarry hUo hd hgs hgloc hcV hdV)
    fun q hq v hv => ((hcarry hUo' hc hhs hhloc hdV hcV q hq).subset
      (mem_image_of_mem _ (show ((0, v) : EuclideanSpace ℝ (Fin 1) × F) ∈ levelwise f q from
        ⟨rfl, hv⟩))).1
  let B := collarMapDiffeomorph hd hdi (Γ 1) (hΓ.fix_far 1)
  let B' := collarMapDiffeomorph hd hdi (Γ' 1) (hΓ'.fix_far 1)
  let Φ := B'.trans B.symm
  let stage : (ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)) → unitInterval × X → X :=
    fun Θ p => B.symm (collarMap d (Θ (p.1 : ℝ)) p.2)
  have hcont : ∀ {Θ}, IsCollarIsotopy Θ R → Continuous (stage Θ) := fun hΘ =>
    B.symm.continuous.comp ((contMDiff_uncurry_collarMap hd hdi hΘ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hzero : ∀ {Θ}, IsCollarIsotopy Θ R → ∀ w, stage Θ (0, w) = B.symm w := fun {Θ} hΘ w => by
    show B.symm (collarMap d (Θ 0) w) = _
    rw [show (Θ 0 : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id from
      funext hΘ.zero, collarMap_id hdi]
  let h₁ : (ContinuousMap.mk B.symm B.symm.continuous).Homotopy (ContinuousMap.id X) :=
    { toFun := stage Γ
      continuous_toFun := hcont hΓ
      map_zero_left := hzero hΓ
      map_one_left := fun w => B.symm_apply_apply w }
  let h₂ : (ContinuousMap.mk B.symm B.symm.continuous).Homotopy ⟨Φ, Φ.continuous⟩ :=
    { toFun := stage Γ'
      continuous_toFun := hcont hΓ'
      map_zero_left := hzero hΓ'
      map_one_left := fun _ => rfl }
  have hcase : ∀ t, ∃ Θ ∈ ({Γ, Γ'} : Set _), ∃ s : unitInterval,
      (fun w => (h₁.symm.trans h₂) (t, w)) = fun w => stage Θ (s, w) := fun t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine ⟨Γ, Or.inl rfl, unitInterval.symm ⟨2 * t, (unitInterval.mul_pos_mem_iff
        zero_lt_two).2 ⟨t.2.1, ht⟩⟩, funext fun w => ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply, dif_pos ht]
      exact ContinuousMap.Homotopy.symm_apply _ _
    · refine ⟨Γ', Or.inr rfl, ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 ht).le, t.2.2⟩⟩, funext fun w => ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply, dif_neg ht]
      rfl
  have hiso : ∀ {Θ}, Θ ∈ ({Γ, Γ'} : Set _) → IsCollarIsotopy Θ R := by
    rintro Θ (rfl | rfl)
    exacts [hΓ, hΓ']
  have hBV : ∀ w, CarriesAt J' J' V V B.symm w := fun w => by
    obtain ⟨w, rfl⟩ := B.surjective w
    exact (carriesAt_collarMap hd hdi hdV (hΓ.fix_far 1) (fun p => (hΓf 1 p).1) w).symm (by simp)
  have hin : ∀ (Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) q,
      B.symm (collarMap d Θ (d q)) = d ((Γ 1).symm (Θ q)) := fun Θ q => by
    rw [collarMap_apply hdi]
    refine B.toEquiv.symm_apply_eq.2 ?_
    show d (Θ q) = collarMap d (Γ 1) (d ((Γ 1).symm (Θ q)))
    rw [collarMap_apply hdi, Diffeomorph.apply_symm_apply]
  obtain ⟨δ', hδ', hδU⟩ := exists_forall_halfLineCoord_lt_mem hUo hU0
  refine ⟨Φ, min ε (min (δ / 4) δ'), (h₁.symm.trans h₂).toContinuousMap,
    lt_min hε (lt_min (by positivity) hδ'), fun p hp => ?_, fun oX oP hP => ?_,
    fun w => (h₁.symm.trans h₂).apply_zero w, fun w => (h₁.symm.trans h₂).apply_one w,
    fun t => ?_, fun t y => ?_, ⟨d '' {p | halfLineCoord p.1 ≤ R},
      isClosed_image_halfLineCoord_le hd.contMDiff.continuous R, ?_, ?_, fun t w hw => ?_⟩,
    fun t w => ?_⟩
  · have hp' := hp.trans_le (min_le_right _ _)
    show B.symm (collarMap d (Γ' 1) (c p)) = c' p
    rw [← hgs p (hδU p (hp'.trans_le (min_le_right _ _))), hin,
      hnear p (hp.trans_le (min_le_left _ _)), Diffeomorph.symm_apply_apply]
    exact shrunkCollar_of_lt hδ (hp'.trans_le (min_le_left _ _))
  · have hP' := hP.shrunkCollar hc' hδ
    exact (Orientation.preserves_collarMapDiffeomorph hd hdi hP' (Γ' 1) _).diffeomorph_trans
      (Orientation.preserves_collarMapDiffeomorph hd hdi hP' (Γ 1) _).diffeomorph_symm
  · obtain ⟨Θ, hΘ, s, e⟩ := hcase t
    show Injective fun w => (h₁.symm.trans h₂) (t, w)
    rw [e]
    exact B.symm.injective.comp
      (collarMapDiffeomorph hd hdi (Θ (s : ℝ)) ((hiso hΘ).fix_far _)).injective
  · obtain ⟨Θ, hΘ, s, e⟩ := hcase t
    refine (congrFun e _).trans ?_
    rw [← hd0]
    refine (hin _ _).trans (congrArg d ?_)
    rw [(hiso hΘ).fix_end]
    exact (Γ 1).toEquiv.symm_apply_eq.2 (hΓ.fix_end 1 _).symm
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨_, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩
    exact hdK p
  · obtain ⟨Θ, hΘ, s, e⟩ := hcase t
    refine (congrFun e _).trans ?_
    show B.symm (collarMap d (Θ (s : ℝ)) w) = w
    rw [collarMap_of_notMem_image hdi ((hiso hΘ).fix_far _) hw]
    exact B.toEquiv.symm_apply_eq.2 (collarMap_of_notMem_image hdi (hΓ.fix_far 1) hw).symm
  · obtain ⟨Θ, hΘ, s, e⟩ := hcase t
    show CarriesAt J' J' V V (fun w => (h₁.symm.trans h₂) (t, w)) w
    rw [e]
    refine CarriesAt.comp (f := collarMap d (Θ (s : ℝ))) (hBV _) (carriesAt_collarMap hd hdi hdV
      ((hiso hΘ).fix_far _) (fun p => ?_) w) ?_ (B.symm.mdifferentiable (by simp) _)
    · rcases hΘ with rfl | rfl
      exacts [(hΓf _ p).1, (hΓf _ p).2]
    · exact (contMDiff_collarMap hd hdi (Θ (s : ℝ)).contMDiff
        ((hiso hΘ).fix_far _) w).mdifferentiableAt (by simp)

end Supplements.GraphHQFT
