/-
Flows about the crossing of a transverse pair of maps to the circle.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.CircleFibration.TransversePair
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Phase

/-!
# Flows about the crossing of a transverse pair

Near the level one of each of two transverse maps a flow tangent to the boundary moves its phase
at unit speed, keeping the other phase next to the crossing and at most moving it within the
outside of the square elsewhere.  The two flows make the square of the two small phases the
product of the crossing and a square, and project onto each level.

## Main definitions

* `Circle.CrossingFlows`, `Circle.crossingSet`, `Circle.crossingBox`

## Main results

* `Circle.IsTransversePair.exists_crossingFlows`
* `Circle.CrossingFlows.symm`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter

noncomputable section

namespace Circle

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r : ℝ}

/-- The points where both maps are one. -/
def crossingSet (f g : C(N, Circle)) : Set N :=
  {x | f x = 1 ∧ g x = 1}

/-- The points where both phases are smaller than `r`. -/
def crossingBox (f g : C(N, Circle)) (r : ℝ) : Set N :=
  {x | |phase f x| < r ∧ |phase g x| < r}

/-- A flow that moves the phase of `f` at unit speed where it is smaller than `r`, keeps that of
`g` where both are, and does not carry a point into or out of that square otherwise. -/
structure PushFlow (f g : C(N, Circle)) (r : ℝ) where
  /-- The field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The flow. -/
  flow : ℝ → N → N
  continuous_flow : Continuous fun p : ℝ × N => flow p.1 p.2
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ s t x, flow (s + t) x = flow s (flow t x)
  tangent : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → field x 0 = 0
  speed_fst : ∀ x, |phase f x| < r → angularSpeed (𝓡∂ 3) f x (field x) = 1
  speed_snd : ∀ x ∈ crossingBox f g r, angularSpeed (𝓡∂ 3) g x (field x) = 0
  phase_fst : ∀ x s, |phase f x| < r → |s| < r → phase f (flow s x) = phase f x + s
  phase_snd : ∀ x s, |phase f x| < r → |s| < r →
    (|phase g (flow s x)| < r ↔ |phase g x| < r) ∧
      (|phase g x| < r → phase g (flow s x) = phase g x)

/-- Flows moving each of the two phases. -/
structure CrossingFlows (f g : C(N, Circle)) (r : ℝ) where
  pos : 0 < r
  le : r ≤ 1 / 8
  /-- The flow moving the first phase. -/
  left : PushFlow f g r
  /-- The flow moving the second phase. -/
  right : PushFlow g f r

/-- The flows with the maps exchanged. -/
def CrossingFlows.symm (D : CrossingFlows f g r) : CrossingFlows g f r :=
  ⟨D.pos, D.le, D.right, D.left⟩

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- A field along which two maps turn forward on a closed set on which they have one. -/
private theorem exists_field_pos_pair {a b : N → Circle}
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ))
    (hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ)) {A : Set N} (hA : IsClosed A)
    (h : ∀ x ∈ A, ∃ X : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧
      0 < angularSpeed (𝓡∂ 3) a x X ∧ 0 < angularSpeed (𝓡∂ 3) b x X) :
    ∃ v : (x : N) → TangentSpace (𝓡∂ 3) x,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0) ∧
      ∀ x ∈ A, 0 < angularSpeed (𝓡∂ 3) a x (v x) ∧ 0 < angularSpeed (𝓡∂ 3) b x (v x) := by
  let t : (x : N) → Set (TangentSpace (𝓡∂ 3) x) := fun x =>
    {u | ((𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) u 0 = 0) ∧
      (x ∈ A → 0 < angularSpeed (𝓡∂ 3) a x u ∧ 0 < angularSpeed (𝓡∂ 3) b x u)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x u hu w hw p q hp hq hpq
    refine ⟨fun hx => ?_, fun hxA => ?_⟩
    · have key : ∀ u w : (EuclideanSpace ℝ (Fin 3)), u 0 = 0 → w 0 = 0 → (p • u + q • w) 0 = 0 :=
        fun u w hu hw => by simp [hu, hw]
      exact key u w (hu.1 hx) (hw.1 hx)
    · have key : ∀ c : N → Circle, 0 < angularSpeed (𝓡∂ 3) c x u →
          0 < angularSpeed (𝓡∂ 3) c x w →
          0 < angularSpeed (𝓡∂ 3) c x (p • (show (EuclideanSpace ℝ (Fin 3)) from u) +
              q • (show (EuclideanSpace ℝ (Fin 3)) from w)) :=
        fun c h1 h2 => by
          rw [angularSpeed_add, angularSpeed_smul, angularSpeed_smul]
          rcases hp.lt_or_eq with hp' | hp'
          · exact add_pos_of_pos_of_nonneg (mul_pos hp' h1) (mul_nonneg hq h2.le)
          · rw [← hp', zero_mul, zero_add]
            exact mul_pos (by linarith) h2
      exact ⟨key a (hu.2 hxA).1 (hw.2 hxA).1, key b (hu.2 hxA).2 (hw.2 hxA).2⟩
  suffices hloc : ∀ x₀ : N, ∃ U ∈ 𝓝 x₀, ∃ σ : (y : N) → TangentSpace (𝓡∂ 3) y,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ 3) N)) U ∧
        ∀ y ∈ U, σ y ∈ t y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ 3)
      (TangentSpace (𝓡∂ 3)) (n := ⊤) t ht hloc
    exact ⟨fun x => s x, s.contMDiff, fun x => (hs x).1, fun x => (hs x).2⟩
  intro x₀
  by_cases hx₀A : x₀ ∈ A
  swap
  · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hx₀A, fun _ => 0, (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡∂ 3) (M := N))).contMDiffOn, fun y hy => ⟨fun _ => rfl, fun h => absurd h hy⟩⟩
  obtain ⟨X, hX0, hXa, hXb⟩ := h x₀ hx₀A
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3)) x₀ with he
  set σ : (y : N) → TangentSpace (𝓡∂ 3) y := fun y => e.symm y X with hσ
  have hσs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ 3) N)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := X)).congr fun y hy => ?_
    simp [hσ, hy]
  have hσc : ∀ y ∈ (extChartAt (𝓡∂ 3) x₀).source,
      σ y = tangentCoordChange (𝓡∂ 3) x₀ y y X := fun y hy => by
    rw [extChartAt_source] at hy
    rw [hσ, tangentCoordChange, ← TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ 3) hy]
    exact (e.symmL_apply (R := ℝ)
      (by rw [he, TangentBundle.trivializationAt_baseSet]; exact hy) X).symm
  have hx₀ := mem_extChartAt_source (I := 𝓡∂ 3) x₀
  have hbase : e.baseSet = (extChartAt (𝓡∂ 3) x₀).source := by
    rw [he, TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have hopen : ∀ {c : N → Circle}, (ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (c y : ℂ)) →
      IsOpen (e.baseSet ∩ (fun y => angularSpeed (𝓡∂ 3) c y (σ y)) ⁻¹' Ioi 0) := fun {c} hc => by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) e.open_baseSet isOpen_Ioi
    refine ContinuousAt.continuousWithinAt ?_
    have hv := (hσs y hy).contMDiffAt (e.open_baseSet.mem_nhds hy)
    exact (((contMDiff_re hc).continuous.continuousAt.mul
      (Manifold.contMDiffAt_mfderiv_apply (contMDiff_im hc y) hv).continuousAt).sub
      ((contMDiff_im hc).continuous.continuousAt.mul
        (Manifold.contMDiffAt_mfderiv_apply (contMDiff_re hc y) hv).continuousAt))
  have hσx : ∀ c : N → Circle,
      angularSpeed (𝓡∂ 3) c x₀ (σ x₀) = angularSpeed (𝓡∂ 3) c x₀ X := fun c => by
    rw [hσc x₀ hx₀]
    erw [tangentCoordChange_self hx₀]
  set V := (e.baseSet ∩ (fun y => angularSpeed (𝓡∂ 3) a y (σ y)) ⁻¹' Ioi 0) ∩
    (e.baseSet ∩ (fun y => angularSpeed (𝓡∂ 3) b y (σ y)) ⁻¹' Ioi 0)
  have hV : IsOpen V := (hopen ha).inter (hopen hb)
  have hxV : x₀ ∈ V := ⟨⟨hbase ▸ hx₀, hXa.trans_eq (hσx a).symm⟩,
    hbase ▸ hx₀, hXb.trans_eq (hσx b).symm⟩
  have hVb : V ⊆ e.baseSet := fun y hy => hy.1.1
  by_cases hbd : (𝓡∂ 3).IsBoundaryPoint x₀
  · refine ⟨V, hV.mem_nhds hxV, σ, hσs.mono hVb,
      fun y hy => ⟨fun hyb => ?_, fun _ => ⟨hy.1.2, hy.2.2⟩⟩⟩
    have hy' : y ∈ (extChartAt (𝓡∂ 3) x₀).source := hbase ▸ hVb hy
    rw [hσc y hy']
    exact tangentCoordChange_symm_apply_zero hy' hyb (hX0 hbd)
  · have hi : IsOpen ((𝓡∂ 3).interior N) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
    refine ⟨_, (hV.inter hi).mem_nhds ⟨hxV,
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hbd⟩, σ,
      hσs.mono fun y hy => hVb hy.1, fun y hy => ⟨fun hyb => ?_, fun _ => ⟨hy.1.1.2, hy.1.2.2⟩⟩⟩
    exact absurd hyb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy.2)

omit [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- A set where a continuous phase is small lies in a given neighbourhood of the level. -/
private theorem exists_pos_forall_abs_phase_lt {U : Set N} (hU : IsOpen U) {c : N → ℝ}
    (hc : Continuous c) (h0 : ∀ x, 0 ≤ c x) (h : ∀ x, c x = 0 → x ∈ U) :
    ∃ η > (0 : ℝ), ∀ x, c x < η → x ∈ U := by
  rcases (Uᶜ : Set N).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => by_contra fun hx => (he.le hx :)⟩
  obtain ⟨z, hz, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
  exact ⟨c z, lt_of_le_of_ne (h0 z) fun e => hz (h z e.symm),
    fun x hx => by_contra fun hxU => (hmin hxU : c z ≤ c x).not_gt hx⟩

/-- A field of unit speed for the first map near its level, of none for the second next to the
crossing. -/
private theorem exists_crossing_field (h : IsTransversePair f g) :
    ∃ (X : (x : N) → TangentSpace (𝓡∂ 3) x) (OF OC : Set N),
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0) ∧
      IsOpen OF ∧ IsOpen OC ∧ (∀ x, f x = 1 → x ∈ OF) ∧ crossingSet f g ⊆ OC ∧
      (∀ x ∈ OF, angularSpeed (𝓡∂ 3) f x (X x) = 1) ∧
      ∀ x ∈ OC, angularSpeed (𝓡∂ 3) g x (X x) = 0 := by
  have hf := h.contMDiff_left
  have hg := h.contMDiff_right
  have hC : IsClosed (crossingSet f g) :=
    (isClosed_eq f.continuous continuous_const).inter (isClosed_eq g.continuous continuous_const)
  set p : N → Circle := fun y => f y * g y with hp
  set q : N → Circle := fun y => f y * (g y)⁻¹ with hq
  set q' : N → Circle := fun y => g y * (f y)⁻¹ with hq'
  have hps := contMDiff_mul hf hg
  have hqs := contMDiff_mul hf (contMDiff_inv hg)
  have hq's := contMDiff_mul hg (contMDiff_inv hf)
  have sp : ∀ {a b : N → Circle}, (ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ)) →
      (ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ)) → ∀ x (v : (EuclideanSpace ℝ (Fin 3))),
      angularSpeed (𝓡∂ 3) (fun y => a y * b y) x v =
        angularSpeed (𝓡∂ 3) a x v + angularSpeed (𝓡∂ 3) b x v := fun ha hb x v =>
    angularSpeed_mul (ha.of_le (by simp)) (hb.of_le (by simp)) v
  have si : ∀ {b : N → Circle}, (ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ)) → ∀ x
      (v : (EuclideanSpace ℝ (Fin 3))),
      angularSpeed (𝓡∂ 3) (fun y => (b y)⁻¹) x v = -angularSpeed (𝓡∂ 3) b x v := fun hb x v =>
    angularSpeed_inv (hb.of_le (by simp)) v
  obtain ⟨A, hA, hAt, hAC⟩ := exists_field_pos_pair (a := p) (b := q) hps hqs hC fun x hx => by
    obtain ⟨v, hv0, hv, hv'⟩ := h.exists_pos_left x hx.1
    refine ⟨v, hv0, ?_, ?_⟩
    · rw [hp, sp hf hg, hv' hx.2, add_zero]; exact hv
    · rw [hq, sp hf (contMDiff_inv hg), si hg, hv' hx.2, neg_zero, add_zero]; exact hv
  obtain ⟨B, hB, hBt, hBC⟩ := exists_field_pos_pair (a := p) (b := q') hps hq's hC fun x hx => by
    obtain ⟨v, hv0, hv, hv'⟩ := h.exists_pos_right x hx.2
    refine ⟨v, hv0, ?_, ?_⟩
    · rw [hp, sp hf hg, hv' hx.1, zero_add]; exact hv
    · rw [hq', sp hg (contMDiff_inv hf), si hf, hv' hx.1, neg_zero, add_zero]; exact hv
  set fA : N → ℝ := fun x => angularSpeed (𝓡∂ 3) f x (A x)
  set gA : N → ℝ := fun x => angularSpeed (𝓡∂ 3) g x (A x)
  set fB : N → ℝ := fun x => angularSpeed (𝓡∂ 3) f x (B x)
  set gB : N → ℝ := fun x => angularSpeed (𝓡∂ 3) g x (B x)
  set D : N → ℝ := fun x => fA x * gB x - gA x * fB x
  have hD : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D :=
    ((contMDiff_angularSpeed hf hA).mul (contMDiff_angularSpeed hg hB)).sub
      ((contMDiff_angularSpeed hg hA).mul (contMDiff_angularSpeed hf hB))
  have hDC : ∀ x ∈ crossingSet f g, 0 < D x := fun x hx => by
    obtain ⟨h1, h2⟩ := hAC x hx
    obtain ⟨h3, h4⟩ := hBC x hx
    show 0 < fA x * gB x - gA x * fB x
    have e1 : 0 < fA x + gA x := h1.trans_eq (sp hf hg x (A x))
    have e2 : 0 < fA x + -gA x := h2.trans_eq
      ((sp hf (contMDiff_inv hg) x (A x)).trans (congrArg (fA x + ·) (si hg x (A x))))
    have e3 : 0 < fB x + gB x := h3.trans_eq (sp hf hg x (B x))
    have e4 : 0 < gB x + -fB x := h4.trans_eq
      ((sp hg (contMDiff_inv hf) x (B x)).trans (congrArg (gB x + ·) (si hf x (B x))))
    nlinarith [mul_pos e1 e4, mul_pos e2 e3]
  have hP : IsClosed {x | D x ≤ 0} := isClosed_le hD.continuous continuous_const
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 3) hP hC
    (disjoint_left.2 fun x hx hxC => (hDC x hxC).not_ge hx)
  have hc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * (D x)⁻¹ := fun x => by
    by_cases hx : D x ≤ 0
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) x hx] with y hy
      rw [hy, zero_mul]
    · exact χ.contMDiff.contMDiffAt.mul ((hD x).inv₀ (not_le.1 hx).ne')
  obtain ⟨W, O₂, hW, hWt, hO₂, hFO₂, hW1⟩ := exists_field_angularSpeed_eq_one_near hf 1
    fun x hx => by
      obtain ⟨v, hv0, hv, -⟩ := h.exists_pos_left x hx
      exact ⟨v, hv0, hv.ne'⟩
  obtain ⟨OC, hOC, hCOC, hOC1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨fun x => ((χ x * (D x)⁻¹ * gB x) • A x + (-(χ x * (D x)⁻¹ * gA x)) • B x) +
      (1 - χ x) • W x, O₂, OC,
    ((((hc.mul (contMDiff_angularSpeed hg hB)).of_le (by simp)).smul_section
      (hA.of_le (by simp))).add_section
      ((((hc.mul (contMDiff_angularSpeed hg hA)).neg).of_le (by simp)).smul_section
        (hB.of_le (by simp)))).add_section
      (((contMDiff_const.sub χ.contMDiff).of_le (by simp)).smul_section hW),
    fun x hx => ?_, hO₂, hOC, fun x hx => hFO₂ hx, hCOC, fun x hx => ?_, fun x hx => ?_⟩
  · have key : ∀ a b c : (EuclideanSpace ℝ (Fin 3)), a 0 = 0 → b 0 = 0 → c 0 = 0 → ∀ s t u : ℝ,
        (s • a + t • b + u • c) 0 = 0 := fun a b c ha hb hc s t u => by simp [ha, hb, hc]
    exact key _ _ _ (hAt x hx) (hBt x hx) (hWt x hx) _ _ _
  · have hval : angularSpeed (𝓡∂ 3) f x
        (((χ x * (D x)⁻¹ * gB x) • (show (EuclideanSpace ℝ (Fin 3)) from A x) +
          (-(χ x * (D x)⁻¹ * gA x)) • (show (EuclideanSpace ℝ (Fin 3)) from B x)) +
              (1 - χ x) • (show (EuclideanSpace ℝ (Fin 3)) from W x)) =
        χ x * (D x)⁻¹ * D x + (1 - χ x) * 1 := by
      rw [angularSpeed_add, angularSpeed_add, angularSpeed_smul, angularSpeed_smul,
        angularSpeed_smul]
      erw [hW1 x hx]
      show χ x * (D x)⁻¹ * gB x * fA x + -(χ x * (D x)⁻¹ * gA x) * fB x + (1 - χ x) * 1 = _
      ring
    refine hval.trans ?_
    by_cases hD0 : D x = 0
    · have hχx : χ x = 0 := (eventually_nhdsSet_iff_forall.1 hχ0 x hD0.le).self_of_nhds
      rw [hχx]; ring
    · field_simp
      ring
  · have hval : angularSpeed (𝓡∂ 3) g x
        (((χ x * (D x)⁻¹ * gB x) • (show (EuclideanSpace ℝ (Fin 3)) from A x) +
          (-(χ x * (D x)⁻¹ * gA x)) • (show (EuclideanSpace ℝ (Fin 3)) from B x)) +
              (1 - χ x) • (show (EuclideanSpace ℝ (Fin 3)) from W x)) =
        χ x * (D x)⁻¹ * gB x * gA x + -(χ x * (D x)⁻¹ * gA x) * gB x := by
      rw [angularSpeed_add, angularSpeed_add, angularSpeed_smul, angularSpeed_smul,
        angularSpeed_smul, show χ x = 1 from hOC1 hx, sub_self, zero_mul, add_zero]
    exact hval.trans (by ring)

/-- The flow of the first phase. -/
private theorem exists_pushFlow (h : IsTransversePair f g) :
    ∃ r > (0 : ℝ), ∀ r' ∈ Ioc 0 r, Nonempty (PushFlow f g r') := by
  obtain ⟨X, OF, OC, hX, hXt, hOF, hOC, hFOF, hCOC, hXf, hXg⟩ := exists_crossing_field h
  obtain ⟨Φ, hΦc, hΦ0, hΦ, hΦadd⟩ := Manifold.exists_continuous_flow_of_tangent hX hXt
  set P : ℝ → N → N := fun s => Φ (2 * π * s)
  have hPc : Continuous fun z : ℝ × N => P z.1 z.2 :=
    hΦc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  have hu := continuous_abs_phase f.continuous
  have hv := continuous_abs_phase g.continuous
  -- where the speeds are right
  obtain ⟨η₁, hη₁, h₁⟩ := exists_pos_forall_abs_phase_lt hOF hu (fun x => abs_nonneg _)
    fun x hx => hFOF x (phase_eq_zero_iff.1 (abs_eq_zero.1 hx))
  obtain ⟨η₂, hη₂, h₂⟩ := exists_pos_forall_abs_phase_lt hOC (hu.max hv)
    (fun x => le_max_of_le_left (abs_nonneg _)) fun x hx => hCOC
      ⟨phase_eq_zero_iff.1 (abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hx.le)
          (abs_nonneg _))),
        phase_eq_zero_iff.1 (abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hx.le)
          (abs_nonneg _)))⟩
  set ρ := min (min η₁ η₂) (1 / 8) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hη₁ hη₂) (by norm_num)
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  have hρ1 : ρ ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  -- a time in which the absolute phases hardly move
  have hOpen : IsOpen ({z : ℝ × N | |(|phase f (P z.1 z.2)| - |phase f z.2|)| < ρ / 8} ∩
      {z | |(|phase g (P z.1 z.2)| - |phase g z.2|)| < ρ / 8}) :=
    (isOpen_lt (((hu.comp hPc).sub (hu.comp continuous_snd)).abs) continuous_const).inter
      (isOpen_lt (((hv.comp hPc).sub (hv.comp continuous_snd)).abs) continuous_const)
  obtain ⟨T, V, hT, -, h0T, hV, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := N)) hOpen (fun z hz => by
      obtain ⟨hz0, -⟩ := hz
      have : P z.1 z.2 = z.2 := by
        rw [show z.1 = 0 from hz0]
        show Φ (2 * π * 0) z.2 = z.2
        rw [mul_zero, hΦ0]
      simp only [mem_inter_iff, mem_ofPred_eq, this, sub_self, abs_zero]
      exact ⟨by linarith, by linarith⟩)
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT 0 (h0T rfl)
  have hmove : ∀ s x, |s| < ε → |(|phase f (P s x)| - |phase f x|)| < ρ / 8 ∧
      |(|phase g (P s x)| - |phase g x|)| < ρ / 8 := fun s x hs => by
    have := hsub (show (s, x) ∈ T ×ˢ V from
      ⟨hεT (by rwa [mem_ball_zero_iff, Real.norm_eq_abs]), hV (mem_univ x)⟩)
    exact this
  set d := min ε (ρ / 8) with hd
  have hd0 : 0 < d := lt_min hε (by linarith)
  have hdε : d ≤ ε := min_le_left _ _
  have hdρ : d ≤ ρ / 8 := min_le_right _ _
  -- the phases along the flow
  have hfst : ∀ x s, |phase f x| < ρ / 2 → |s| < d → phase f (P s x) = phase f x + s := by
    intro x s hx hs
    have hturn : f (Φ (2 * π * s) x) = Circle.exp (2 * π * s) * f x := by
      have hJ : ∀ τ ∈ Ioo (-(2 * π * d)) (2 * π * d),
          angularSpeed (𝓡∂ 3) f (Φ τ x) (X (Φ τ x)) = 1 := fun τ hτ => by
        refine hXf _ (h₁ _ ?_)
        have hτ' : |τ / (2 * π)| < ε := by
          rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, abs_lt]
          constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
        have := (hmove _ x hτ').1
        rw [show P (τ / (2 * π)) x = Φ τ x by
          show Φ (2 * π * (τ / (2 * π))) x = _
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']] at this
        linarith [(abs_lt.1 this).2]
      obtain ⟨h1, h2⟩ := abs_lt.1 hs
      have := apply_eq_exp_mul_of_angularSpeed_eq_one_on (h.contMDiff_left.of_le (by simp)) (hΦ x)
        isOpen_Ioo isPreconnected_Ioo hJ (t := 2 * π * s)
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      rwa [hΦ0] at this
    refine phase_eq_of_exp ?_ ?_
    · have := abs_add_le (phase f x) s
      linarith
    · rw [mul_add, Circle.exp_add, exp_phase, mul_comm]
      exact hturn.symm
  have hsnd : ∀ x s, |phase f x| < ρ / 2 → |phase g x| < ρ / 2 → |s| < d →
      phase g (P s x) = phase g x := by
    intro x s hx hy hs
    set k : N → Circle := fun y => f y * g y
    have hks := contMDiff_mul h.contMDiff_left h.contMDiff_right
    have hin : ∀ τ ∈ Ioo (-(2 * π * d)) (2 * π * d), Φ τ x ∈ OC ∧ Φ τ x ∈ OF := fun τ hτ => by
      have hτ' : |τ / (2 * π)| < ε := by
        rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, abs_lt]
        constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
      have hm := hmove _ x hτ'
      rw [show P (τ / (2 * π)) x = Φ τ x by
        show Φ (2 * π * (τ / (2 * π))) x = _
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']] at hm
      exact ⟨h₂ _ (max_lt (by linarith [(abs_lt.1 hm.1).2]) (by linarith [(abs_lt.1 hm.2).2])),
        h₁ _ (by linarith [(abs_lt.1 hm.1).2])⟩
    have hJ : ∀ τ ∈ Ioo (-(2 * π * d)) (2 * π * d),
        angularSpeed (𝓡∂ 3) k (Φ τ x) (X (Φ τ x)) = 1 := fun τ hτ => by
      refine (angularSpeed_mul (h.contMDiff_left.of_le (by simp))
        (h.contMDiff_right.of_le (by simp)) _).trans ?_
      rw [hXf _ (hin τ hτ).2, hXg _ (hin τ hτ).1, add_zero]
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    have hmem : 2 * π * s ∈ Ioo (-(2 * π * d)) (2 * π * d) :=
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hk := apply_eq_exp_mul_of_angularSpeed_eq_one_on (hks.of_le (by simp)) (hΦ x)
      isOpen_Ioo isPreconnected_Ioo hJ
      (show (0 : ℝ) ∈ Ioo (-(2 * π * d)) (2 * π * d) from
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩) hmem
    rw [hΦ0] at hk
    have hf' : f (Φ (2 * π * s) x) = Circle.exp (2 * π * s) * f x := by
      have := exp_phase f (Φ (2 * π * s) x)
      rw [show phase f (Φ (2 * π * s) x) = phase f x + s from hfst x s hx hs, mul_add,
        Circle.exp_add, exp_phase, mul_comm] at this
      exact this.symm
    have hgeq : g (Φ (2 * π * s) x) = g x := by
      have hk' : f (Φ (2 * π * s) x) * g (Φ (2 * π * s) x) =
          Circle.exp (2 * π * s) * (f x * g x) := hk
      rw [hf', mul_assoc] at hk'
      exact mul_left_cancel (mul_left_cancel hk')
    show Canon.turn _ = Canon.turn _
    rw [show (g (P s x) : ℂ) = g x from congrArg Subtype.val hgeq]
  refine ⟨d, hd0, fun r' hr' => ⟨{
    field := X
    flow := P
    continuous_flow := hPc
    flow_zero := fun x => by show Φ (2 * π * 0) x = x; rw [mul_zero, hΦ0]
    flow_add := fun s t x => by
      show Φ (2 * π * (s + t)) x = Φ (2 * π * s) (Φ (2 * π * t) x)
      rw [mul_add, hΦadd]
    tangent := hXt
    speed_fst := fun x hx => hXf x (h₁ x (by linarith [hr'.2]))
    speed_snd := fun x hx => hXg x (h₂ x (max_lt (by linarith [hx.1, hr'.2])
      (by linarith [hx.2, hr'.2])))
    phase_fst := fun x s hx hs => hfst x s (by linarith [hr'.2]) (hs.trans_le hr'.2)
    phase_snd := fun x s hx hs => ?_ }⟩⟩
  have hs' := hs.trans_le hr'.2
  have hm := (hmove s x (hs'.trans_le hdε)).2
  have heq : |phase g x| < ρ / 2 → phase g (P s x) = phase g x := fun hy =>
    hsnd x s (by linarith [hr'.2]) hy hs'
  refine ⟨?_, fun hy => heq (by linarith [hr'.2])⟩
  rcases lt_or_ge |phase g x| (ρ / 2) with hy | hy
  · rw [heq hy]
  · exact iff_of_false (by linarith [(abs_lt.1 hm).1, hr'.2]) (by linarith [hr'.2])

/-- A transverse pair has crossing flows at every small radius. -/
theorem IsTransversePair.exists_crossingFlows (h : IsTransversePair f g) :
    ∃ r, Nonempty (CrossingFlows f g r) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pushFlow h
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pushFlow h.symm
  set r := min (min r₁ r₂) (1 / 8)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
  obtain ⟨P⟩ := h₁ r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨Q⟩ := h₂ r ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩
  exact ⟨r, ⟨⟨hr, min_le_right _ _, P, Q⟩⟩⟩

end Circle

end
