/-
The sign of the solid torus of a filling is local.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ParityExcision
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CoreField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.FillingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GlueParity

/-!
# The sign of the solid torus of a filling is local

An outward field of a manifold goes to the filled manifold in two ways: completed along the core,
and glued to an outward field of the solid torus.  The two agree off the solid torus, and on it
neither sees the field, so by excision the product of their signs in a closing of the filled
manifold is one sign for all fields.  The closing of the filled manifold therefore has against
the glued field the sign of the gluing times that of the filling times that of the composed
closing.

## Main results

* `SeibergWitten.TorsionSide.FillingTorus.fieldSign_seamField_mul_fillField`: locality.
* `SeibergWitten.TorsionSide.FillingTorus.fieldSign_seamField`: the sign against a glued field.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

open TorusManifold

/-- Two outward fields with one vector field have one sign in every closing. -/
theorem TorusManifold.Closing.fieldSign_eq_of_toFun_eq {M : TorusManifold} (κ : M.Closing)
    {Q Q' : M.OutwardField} (h : Q.toFun = Q'.toFun) : κ.fieldSign Q = κ.fieldSign Q' := by
  have hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X' :=
    fun X X' => closedParity_eq_of_segment X X'
  rw [← κ.fieldSign_raise Q hseg (max Q.bound Q'.bound) (le_max_left _ _),
    ← κ.fieldSign_raise Q' hseg (max Q.bound Q'.bound) (le_max_right _ _), Closing.fieldSign,
    Closing.fieldSign]
  refine congrArg _ (congrArg _ (funext fun x => κ.capField_congr ?_ fun y _ => congrFun h y))
  rfl

/-- The cut-off which narrows the turn of a seam. -/
private def narrowBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- What is taken from the turn of a seam to narrow it. -/
private def narrowTurn (p : Torus × ℝ) : TangentSpace endModel p :=
  (narrowBump p.2 - 1) • seamDirection p

private theorem narrowTurn_eq_zero {p : Torus × ℝ} (h : 1 ≤ |p.2|) : narrowTurn p = 0 := by
  rw [narrowTurn, seamDirection_eq_zero h, smul_zero]

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- A point of the solid torus in the image of the unfilled manifold is on the filled end. -/
private theorem exists_torusEnd_of_incl_eq (hf : f.IsLinear) {q : Circle × ℂ} {z : E.carrier}
    (h : f.solidTorus q = f.incl z) :
    ∃ a, z = E.torusEnd f.slot (a, -Real.log ‖q.2‖) ∧ q.2 ≠ 0 := by
  obtain ⟨φ, -, hφ⟩ := hf
  have hq : q.2 ≠ 0 := fun h0 =>
    f.range_incl_eq_compl.le (mem_range_self z) ⟨q, h0, h⟩
  obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge hq
  obtain ⟨a, rfl⟩ := φ.surjective b
  refine ⟨a, f.isOpenEmbedding_incl.injective ?_, hq⟩
  rw [norm_snd_coreCoordinates, Real.log_exp, neg_neg]
  exact h.symm.trans (hφ (a, t)).symm

end TorusFilling

namespace FillingTorus

variable {E M : TorusManifold} {f : TorusFilling E M} (T : FillingTorus f) {Q Q' : E.OutwardField}
  {R : T.piece.OutwardField} (hQ : Q.bound ≤ -1) (hQ' : Q'.bound ≤ -1) (hR : R.bound ≤ -1)

/-- The seam of the gluing of a filling. -/
private abbrev chart : Torus × ℝ → M.carrier :=
  T.gluing.seamChart (0 : Fin 1)

private theorem torusEnd_notMem_range_chart (j : Fin M.numEnds) (p : Torus × ℝ) :
    M.torusEnd j p ∉ range T.chart := by
  rintro ⟨p', h⟩
  obtain ⟨i, rfl⟩ := f.endEquiv.surjective j
  rw [← f.incl_torusEnd] at h
  exact i.2 (E.torusEnd_inj (f.isOpenEmbedding_incl.injective h)).1.symm

private theorem pushFieldZero_chart (p : Torus × ℝ) :
    pushFieldZero (I := 𝓡 3) T.chart narrowTurn (T.chart p) =
      mfderiv endModel (𝓡 3) T.chart p (narrowTurn p) :=
  pushFieldZero_apply (T.gluing.injective_seamChart _) narrowTurn p

/-- The glued field with a weight of the narrowing. -/
private def narrowFun (Q : E.OutwardField) (R : T.piece.OutwardField) (s : ℝ) : M.Field := fun y =>
  T.gluing.seamFun Q R y + s • pushFieldZero T.chart narrowTurn y

private theorem contMDiff_narrowFun (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, T.narrowFun Q R s y⟩ : TangentBundle (𝓡 3) M.carrier) := by
  have hturn : ContMDiff endModel endModel.tangent ∞
      fun p => (⟨p, narrowTurn p⟩ : TangentBundle endModel (Torus × ℝ)) :=
    ContMDiff.smul_section (((narrowBump.contDiff.sub contDiff_const).contMDiff).comp contMDiff_snd)
      contMDiff_seamDirection
  have hseam : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, T.gluing.seamFun Q R y⟩ : TangentBundle (𝓡 3) M.carrier) :=
    ((T.gluing.contMDiff_sidePart Q).add_section
      (T.gluing.symm.contMDiff_sidePart R)).add_section T.gluing.contMDiff_seamPart
  exact hseam.add_section (contMDiff_const.smul_section
    (contMDiff_pushFieldZero (T.gluing.isLocalDiffeomorph_seamChart _)
      (T.gluing.injective_seamChart _) hturn (K := (univ : Set Torus) ×ˢ Icc (-1 : ℝ) 1)
      (isCompact_univ.prod isCompact_Icc) fun p hp => narrowTurn_eq_zero <| by
        by_contra h
        exact hp ⟨trivial, abs_le.1 (not_le.1 h).le⟩))

include hQ hR in
/-- The narrowed field on the seam. -/
private theorem narrowFun_chart (s : ℝ) {p : Torus × ℝ} (hp : |p.2| ≤ 1) :
    T.narrowFun Q R s (T.chart p) = mfderiv endModel (𝓡 3) T.chart p
      ((Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2)) •
        endDirection p + (1 + s * (narrowBump p.2 - 1)) • seamDirection p) := by
  rw [narrowFun, T.gluing.seamFun_seamChart Q R hQ hR (0 : Fin 1) hp,
    T.pushFieldZero_chart, narrowTurn]
  rw [← map_smul, ← map_add]
  congr 1
  module

include hQ hR in
private theorem narrowFun_ne_zero (s : ℝ) (y : M.carrier) : T.narrowFun Q R s y ≠ 0 := by
  have h0 := T.gluing.seamFun_ne_zero Q R hQ hR y
  by_cases hy : y ∈ range T.chart
  swap
  · rwa [narrowFun, pushFieldZero_of_notMem_range _ hy, smul_zero, add_zero]
  obtain ⟨p, rfl⟩ := hy
  rcases le_or_gt 1 |p.2| with hp | hp
  · rw [narrowFun, T.pushFieldZero_chart, narrowTurn_eq_zero hp,
      map_zero, smul_zero, add_zero]
    exact h0
  rcases le_or_gt |p.2| (1 / 2) with hp' | hp'
  · rw [T.narrowFun_chart hQ hR s hp.le, narrowBump.one_of_mem_closedBall
      (by simpa [narrowBump] using hp'), sub_self, mul_zero, add_zero, one_smul,
      ← T.gluing.seamFun_seamChart Q R hQ hR (0 : Fin 1) hp.le]
    exact h0
  · rw [T.narrowFun_chart hQ hR s hp.le]
    intro h
    have h1 := ((T.gluing.isLocalDiffeomorph_seamChart _ p).mfderivToContinuousLinearEquiv
      (by simp)).injective (h.trans (map_zero _).symm)
    set a := Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2) with ha
    have h2 : a * 1 + (1 + s * (narrowBump p.2 - 1)) * (seamBump p.2 * 0) = 0 :=
      congrArg Prod.snd h1
    simp only [mul_one, mul_zero, add_zero] at h2
    rcases lt_abs.1 hp' with hp' | hp'
    · rw [ha, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)] at h2
      norm_num at h2
    · rw [ha, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)] at h2
      norm_num at h2

/-- The glued field with a weight of the narrowing, read from height `-1`. -/
private def narrowField (s : ℝ) : M.OutwardField where
  toFun := T.narrowFun Q R s
  contMDiff := T.contMDiff_narrowFun s
  ne_zero := T.narrowFun_ne_zero hQ hR s
  bound := -1
  apply_torusEnd j p hp := by
    rw [narrowFun, pushFieldZero_of_notMem_range _ (T.torusEnd_notMem_range_chart j p), smul_zero,
      add_zero]
    exact (T.gluing.seamField Q R hQ hR).apply_torusEnd j p ((max_le hQ hR).trans hp)

/-- Narrowing does not change the sign. -/
private theorem fieldSign_narrowField (κ : M.Closing) :
    κ.fieldSign (T.narrowField hQ hR 1) = κ.fieldSign (T.gluing.seamField Q R hQ hR) := by
  have h0 : (T.narrowField hQ hR 0).toFun = (T.gluing.seamField Q R hQ hR).toFun :=
    funext fun y => by
      show T.narrowFun Q R 0 y = T.gluing.seamFun Q R y
      rw [narrowFun, zero_smul, add_zero]
  rw [← κ.fieldSign_eq_of_toFun_eq h0, Closing.fieldSign, Closing.fieldSign,
    closedParity_eq_of_segment (κ.capField (T.narrowField hQ hR 0))
      (κ.capField (T.narrowField hQ hR 1)) (κ.contMDiff_capField _) (κ.contMDiff_capField _)
      fun s x => ?_]
  rw [← κ.capField_combination (T.narrowField hQ hR 0) (T.narrowField hQ hR 1)
    (T.narrowField hQ hR s) rfl rfl s (fun y => ?_) x]
  · exact κ.capField_ne_zero _ x
  · show T.narrowFun Q R s y = (1 - s) • T.narrowFun Q R 0 y + s • T.narrowFun Q R 1 y
    simp only [narrowFun, zero_smul, add_zero, one_smul]
    module

include hQ hR in
/-- Outside a smaller solid torus the narrowed field is the completed one. -/
private theorem narrowFun_eq_fillField (hf : f.IsLinear) {y : M.carrier}
    (hy : y ∉ f.solidTorus '' (univ ×ˢ Metric.closedBall 0 (Real.exp (3 / 4)))) :
    T.narrowFun Q R 1 y = (f.fillField hf (Q.raise (-1) hQ)).toFun y := by
  have hfill : (f.fillField hf (Q.raise (-1) hQ)).toFun y =
      pushFieldZero f.incl Q.toFun y +
        pushFieldZero f.solidTorus (coreField (Closing.capBump (Q.raise (-1) hQ))) y := rfl
  have hcore : pushFieldZero (I := 𝓡 3) f.solidTorus
      (coreField (Closing.capBump (Q.raise (-1) hQ))) y = 0 := by
    by_cases hr : y ∈ range f.solidTorus
    · obtain ⟨q, rfl⟩ := hr
      have hq : Real.exp (3 / 4) < ‖q.2‖ := not_le.1 fun h =>
        hy ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      have he : Real.exp (-(-1 : ℝ)) / 2 ≤ Real.exp (3 / 4) := by
        have h1 := Real.add_one_le_exp (3 / 4 : ℝ)
        have h2 := Real.exp_one_lt_d9
        rw [neg_neg]
        linarith
      rw [pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective,
        show coreField (Closing.capBump (Q.raise (-1) hQ)) q = 0 by
          simp [coreField, (Closing.capBump (Q.raise (-1) hQ)).zero_of_le_dist
            (by rw [dist_zero_right]; exact he.trans hq.le)]
          rfl]
      exact map_zero _
    · exact pushFieldZero_of_notMem_range _ hr
  rw [hfill, hcore, add_zero]
  obtain ⟨z, rfl⟩ : y ∈ range f.incl := by
    rw [f.range_incl_eq_compl]
    rintro ⟨q, hq, rfl⟩
    exact hy ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 (by
      rw [show q.2 = 0 from hq, norm_zero]
      exact (Real.exp_pos _).le)⟩, rfl⟩
  rw [pushFieldZero_apply f.isOpenEmbedding_incl.injective]
  by_cases hz : ∃ p, -1 < p.2 ∧ E.torusEnd f.slot p = z
  · obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨φ, -, hφ⟩ := hf
    have hlt : p.2 < -(3 / 4) := by
      by_contra h
      refine hy ⟨coreCoordinates (φ p.1, p.2), ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩,
        (hφ p).symm⟩
      rw [norm_snd_coreCoordinates]
      exact Real.exp_le_exp.2 (by linarith)
    have habs : |p.2| ≤ 1 := abs_le.2 ⟨hp.le, by linarith⟩
    show T.narrowFun Q R 1 (T.chart p) = _
    rw [T.narrowFun_chart hQ hR 1 habs, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_smul,
      narrowBump.zero_of_le_dist (by
        simp only [narrowBump, dist_zero_right, Real.norm_eq_abs]
        exact le_abs.2 (Or.inr (by linarith)))]
    simp only [zero_sub, mul_neg, mul_one, add_neg_cancel, zero_smul, add_zero]
    rw [Q.apply_torusEnd f.slot p (hQ.trans hp.le)]
    exact DFunLike.congr_fun (mfderiv_comp p
      ((f.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
      ((E.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))) _
  · have hz' : ∀ k : Fin 1, z ∉ E.torusEnd (T.gluing.slot₁ k) '' {p | -1 < p.2} :=
      fun _ ⟨p, hp, h⟩ => hz ⟨p, hp, h⟩
    have hturn : pushFieldZero (I := 𝓡 3) T.chart narrowTurn (f.incl z) = 0 := by
      by_cases hr : f.incl z ∈ range T.chart
      · obtain ⟨p, hp⟩ := hr
        rw [← hp, T.pushFieldZero_chart,
          narrowTurn_eq_zero (le_abs.2 (Or.inr (le_neg.1 (not_lt.1 fun h =>
            hz ⟨p, h, f.isOpenEmbedding_incl.injective hp⟩))))]
        exact map_zero _
      · exact pushFieldZero_of_notMem_range _ hr
    rw [narrowFun, hturn, smul_zero, add_zero]
    exact T.gluing.seamFun_incl₁ Q R hz'

include hQ hQ' in
/-- On the solid torus outward fields are the field along the end. -/
private theorem pushFieldZero_congr (hf : f.IsLinear) {y : M.carrier} (c : E.carrier → ℝ)
    (hy : y ∈ f.solidTorus '' (univ ×ˢ Metric.ball 0 (Real.exp 1))) :
    pushFieldZero (I := 𝓡 3) f.incl (fun z => c z • Q.toFun z) y =
      pushFieldZero f.incl (fun z => c z • Q'.toFun z) y := by
  by_cases hr : y ∈ range f.incl
  · obtain ⟨z, rfl⟩ := hr
    obtain ⟨q, ⟨-, hq⟩, he⟩ := hy
    obtain ⟨a, rfl, hq0⟩ := f.exists_torusEnd_of_incl_eq hf he
    have hp : -1 ≤ -Real.log ‖q.2‖ := by
      have := Real.log_le_log (norm_pos_iff.2 hq0) (mem_ball_zero_iff.1 hq).le
      rw [Real.log_exp] at this
      linarith
    rw [pushFieldZero_apply f.isOpenEmbedding_incl.injective,
      pushFieldZero_apply f.isOpenEmbedding_incl.injective,
      Q.apply_torusEnd f.slot (a, -Real.log ‖q.2‖) (hQ.trans hp),
      Q'.apply_torusEnd f.slot (a, -Real.log ‖q.2‖) (hQ'.trans hp)]
  · rw [pushFieldZero_of_notMem_range _ hr, pushFieldZero_of_notMem_range _ hr]

/-- **Locality of the sign of a solid torus**: in a closing of the filled manifold the product of
the signs against the glued and the completed field is the same for all outward fields. -/
theorem fieldSign_seamField_mul_fillField (hf : f.IsLinear) (κ : M.Closing) :
    κ.fieldSign (T.gluing.seamField Q R hQ hR) * κ.fieldSign (f.fillField hf Q) =
      κ.fieldSign (T.gluing.seamField Q' R hQ' hR) * κ.fieldSign (f.fillField hf Q') := by
  have hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X' :=
    fun X X' => closedParity_eq_of_segment X X'
  have hfill : ∀ {P : E.OutwardField} (hP : P.bound ≤ -1),
      κ.fieldSign (f.fillField hf P) = κ.fieldSign (f.fillField hf (P.raise (-1) hP)) :=
    fun {P} hP => neg_injective (by
      rw [← f.fieldSign_comp hf κ P, ← f.fieldSign_comp hf κ (P.raise (-1) hP),
        Closing.fieldSign_raise _ P hseg])
  rw [← T.fieldSign_narrowField hQ hR κ, ← T.fieldSign_narrowField hQ' hR κ, hfill hQ, hfill hQ']
  simp only [Closing.fieldSign, mul_mul_mul_comm _ _ ((-1 : ℤˣ) ^ M.numEnds)]
  refine congrArg _ ?_
  have hinj := κ.isOpenEmbedding_incl.injective
  have hmap : IsOpenMap (κ.incl ∘ f.solidTorus) :=
    (κ.isOpenEmbedding_incl.comp f.isOpenEmbedding_solidTorus).isOpenMap
  refine closedParity_mul_closedParity_eq κ.numEnds_eq κ.numEnds_eq id
    ((κ.incl ∘ f.solidTorus) '' (univ ×ˢ Metric.ball 0 (Real.exp 1)))
    ((κ.incl ∘ f.solidTorus) '' (univ ×ˢ Metric.closedBall 0 (Real.exp (3 / 4))))
    (hmap _ (isOpen_univ.prod Metric.isOpen_ball)) (fun _ _ _ _ h => h)
    (fun x _ => (Diffeomorph.refl (𝓡 3) κ.space.carrier ∞).isLocalDiffeomorph x)
    (fun x _ => Manifold.Orientation.Preserves.id κ.space.orientation x)
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (κ.incl.continuous.comp f.solidTorus.continuous))
    (image_mono (prod_mono_right
      (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by norm_num)))))
    _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · simp [κ.contMDiff_capField, κ.capField_ne_zero]
  · simp [κ.contMDiff_capField, κ.capField_ne_zero]
  · intro x hx
    refine κ.capField_congr ?_ fun y hy => ?_
    · rfl
    refine T.narrowFun_eq_fillField hQ hR hf fun h => hx ?_
    rw [image_comp, ← hy]
    exact mem_image_of_mem _ h
  · rw [image_id]
    intro x hx
    refine κ.capField_congr ?_ fun y hy => ?_
    · rfl
    refine T.narrowFun_eq_fillField hQ' hR hf fun h => hx ?_
    rw [image_comp, ← hy]
    exact mem_image_of_mem _ h
  · rintro x hx
    rw [image_comp] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mfderiv_id]
    refine ⟨κ.capField_congr ?_ ?_, κ.capField_congr ?_ ?_⟩
    · rfl
    · rintro y' hy'
      obtain rfl := hinj hy'
      have h : T.gluing.sidePart Q y' = T.gluing.sidePart Q' y' :=
        pushFieldZero_congr hQ hQ' hf _ hy
      show T.narrowFun Q R 1 y' = T.narrowFun Q' R 1 y'
      simp only [narrowFun, TorusGluing.seamFun, h]
    · rfl
    · rintro y' hy'
      obtain rfl := hinj hy'
      have h := pushFieldZero_congr hQ hQ' hf (fun _ => (1 : ℝ)) hy
      simp only [one_smul] at h
      show pushFieldZero f.incl Q.toFun y' +
          pushFieldZero f.solidTorus (coreField (Closing.capBump (Q.raise (-1) hQ))) y' =
        pushFieldZero f.incl Q'.toFun y' +
          pushFieldZero f.solidTorus (coreField (Closing.capBump (Q'.raise (-1) hQ'))) y'
      rw [h]
      rfl

variable {g s : ℤˣ}

include hQ in
/-- **The sign against a glued field**: in every closing of the filled manifold it is the sign of
the gluing times that of the filling times that of the composed closing against the field. -/
theorem fieldSign_seamField (hg : T.gluing.HasSign g) (hs : f.HasSign s)
    (h : ∃ R : T.piece.OutwardField, R.bound ≤ -1) (κ : M.Closing) :
    κ.fieldSign (T.gluing.seamField Q h.choose hQ h.choose_spec) =
      g * s * (κ.comp f hs.isLinear).fieldSign Q := by
  have h₁ := hg.exists_field₁
  have key := T.fieldSign_seamField_mul_fillField hQ h₁.choose_spec h.choose_spec hs.isLinear κ
  have hglue : κ.fieldSign (T.gluing.seamField h₁.choose h.choose h₁.choose_spec h.choose_spec) =
      g * κ.sign := hg.fieldSign_gluedField h₁ h κ
  have hcore : κ.fieldSign (f.fillField hs.isLinear h₁.choose) = -(s * κ.sign) := by
    rw [← hs.sign_comp κ, Closing.sign_eq_fieldSign _ h₁, f.fieldSign_comp, neg_neg]
  rw [hglue, hcore, mul_neg, mul_mul_mul_comm, Int.units_mul_self, mul_one] at key
  rw [f.fieldSign_comp, mul_neg, ← neg_mul, ← key, mul_assoc, Int.units_mul_self, mul_one]

end FillingTorus

end SeibergWitten.TorsionSide

end
