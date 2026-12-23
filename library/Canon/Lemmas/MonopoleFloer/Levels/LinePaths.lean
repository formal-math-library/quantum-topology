/-
Paths between moving cylinders with the same ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineTransports
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths

/-!
# Paths between moving cylinders

Between two moving cylinders of a path of data with the same ends there are others.  Their spin-c
structures are isomorphic to that of the first one for other metrics.  So the one-forms of the path
of data on all these cylinders are a family of self-dual forms on the first one.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_formFamily`: these forms.
* `FurtherProofs.MonopoleKnot.DataPath.exists_path`: the path between two moving cylinders, as
  lines between the data at both times.
-/

open MonopoleFloer Set Manifold WithLp
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T}

/-- An isomorphism turns the components of self-dual forms. -/
private theorem value_sum (F : S'.Transport S) (x : M') (a : Fin 4 → ℝ) :
    F.value x (toLp 2 (toLp 2 fun i => ∑ j,
      PropertyP.valueTurn (F.rotation.matrix (F.map x)) j i * a j, 0)) = toLp 2 (toLp 2 a, 0) := by
  have h1 : F.rotation.target (F.map x) (toLp 2 (toLp 2 fun i => ∑ j,
      PropertyP.valueTurn (F.rotation.matrix (F.map x)) j i * a j, 0)) = toLp 2 (toLp 2 a, 0) :=
    ofLp_injective 2 (Prod.ext ((rotateForm (PropertyP.valueTurn (F.rotation.matrix (F.map x)))
      (valueTurn_mul_transpose (F.rotation.mem _))).apply_symm_apply (toLp 2 a)) (mul_zero _))
  refine (congrArg (turnIsometry (F.phase x)) h1).trans ?_
  exact ofLp_injective 2 (Prod.ext rfl (map_zero (phase (F.phase x : ℂ))))

end Values

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' : V} {L L' : TimeLine s s'}

namespace TimeLine

/-- The last one of the lines between two others. -/
theorem between_one (h : L.bound = L'.bound) : L.between L' h 1 = L' := by
  obtain ⟨f, hf, b, hb1, h1, h2⟩ := L'
  obtain rfl : L.bound = b := h
  have h3 : (L.between ⟨f, hf, _, hb1, h1, h2⟩ rfl 1).toFun = f := funext fun τ => by
    show ((1 : ℝ) - 1) • L.toFun τ + (1 : ℝ) • f τ = f τ
    module
  unfold TimeLine.between
  congr

/-- The lines between two slow ones are slow. -/
theorem IsSlow.between {t : V} {ρ : ℝ} {m m' : ℕ} (h : L.IsSlow t ρ m) (h' : L'.IsSlow t ρ m')
    (hb : L.bound = L'.bound) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (L.between L' hb l).IsSlow t ρ (m + m') := by
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨c, hc⟩ := h.exists_eq
  obtain ⟨c', hc'⟩ := h'.exists_eq
  have h1 {a b c : V} (ha : ‖a - c‖ ≤ ρ) (hb : ‖b - c‖ ≤ ρ) : ‖(1 - l) • a + l • b - c‖ ≤ ρ :=
    mem_closedBall_iff_norm.1 (convex_closedBall c ρ (mem_closedBall_iff_norm.2 ha)
      (mem_closedBall_iff_norm.2 hb) (sub_nonneg.2 hl1) hl0 (sub_add_cancel 1 l))
  refine ⟨fun τ => ?_, fun τ => ?_, Fin.append c c', fun a b hab τ hτ => ?_⟩
  · exact h1 (h.norm_sub_le τ) (h'.norm_sub_le τ)
  · have h2 : deriv (L.between L' hb l).toFun τ =
        (1 - l) • deriv L.toFun τ + l • deriv L'.toFun τ :=
      (((L.contDiff.differentiable (by simp) τ).hasDerivAt.const_smul (1 - l)).add
        ((L'.contDiff.differentiable (by simp) τ).hasDerivAt.const_smul l)).deriv
    rw [h2]
    simpa using h1 (c := 0) (by simpa using h.norm_deriv_le τ) (by simpa using h'.norm_deriv_le τ)
  · exact congrArg₂ (fun x y => (1 - l) • x + l • y)
      (hc a b (fun i => Fin.append_left c c' i ▸ hab (Fin.castAdd m' i)) τ hτ)
      (hc' a b (fun i => Fin.append_right c c' i ▸ hab (Fin.natAdd m i)) τ hτ)

end TimeLine

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y V}

/-- The components of the one-forms of the lines between two others. -/
private theorem contMDiff_between (P : DataPath Y V) (h : L.bound = L'.bound) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 4 → ℝ) ∞
      fun z : ℝ × (ℝ × Y) => (Fin.cons 0 fun i => φ z.2.1 *
        P.form ((L.between L' h z.1).toFun z.2.1) z.2.2 i / 2 : Fin 4 → ℝ) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : ℝ × (ℝ × Y) => z.2.1 := contMDiff_fst.comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, V) ∞
      fun z : ℝ × (ℝ × Y) => (1 - z.1) • L.toFun z.2.1 + z.1 • L'.toFun z.2.1 :=
    ((contMDiff_const.sub contMDiff_fst).smul (L.contDiff.contMDiff.comp h2)).add
      (contMDiff_fst.smul (L'.contDiff.contMDiff.comp h2))
  have h4 (i : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞
      fun z : ℝ × (ℝ × Y) => φ z.2.1 *
        P.form ((1 - z.1) • L.toFun z.2.1 + z.1 • L'.toFun z.2.1) z.2.2 i / 2 :=
    ((hφ.contMDiff.comp h2).mul (contMDiff_pi_space.1 (P.contMDiff_form.comp
      (h3.prodMk (contMDiff_snd.comp contMDiff_snd))) i)).div_const 2
  exact contMDiff_pi_space.2 fun i => Fin.cases contMDiff_const h4 i

variable [ConnectedSpace Y]

/-- Self-dual forms on a moving cylinder have the same components in all charts. -/
private theorem turn_eq (k : (P.lineFrame L).Index) (x : ℝ × Y) (a : Fin 4 → ℝ) :
    (P.line L).targets.turn k x (toLp 2 (toLp 2 a, 0)) = toLp 2 (toLp 2 a, 0) := by
  have h1 : PropertyP.valueTurn (((P.comp L.contDiff).datum 0).metric.cylinder.turn k x) = 1 := by
    have h2 : ((P.comp L.contDiff).datum 0).metric.cylinder.turn k x = 1 := by
      refine (congrArg cylinderTurn (sliceCover_turn _ _ _ k x.2)).trans ?_
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]
    rw [h2, valueTurn_one]
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_)
    (map_zero ((P.line L).minus.turn k x)))
  refine ((MetricBundle.trivial ((P.comp L.contDiff).datum 0).metric.cylinder ℝ).values_turn_apply
    k x (toLp 2 a) i).trans ?_
  rw [h1]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rfl

/-- Components which depend smoothly on a parameter give a smooth family of self-dual forms. -/
private theorem contMDiffOn_read {a : ℝ × (ℝ × Y) → Fin 4 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 4 → ℝ) ∞ a)
    (k : (P.lineFrame L).Index) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, PairSpace) ∞ (fun z : ℝ × (ℝ × Y) =>
      (P.line L).targets.read k (fun x => toLp 2 (toLp 2 (a (z.1, x)), 0)) z.2)
        (univ ×ˢ (P.lineFrame L).source k) := by
  let J : (Fin 4 → ℝ) →ₗ[ℝ] PairSpace :=
    (WithLp.linearEquiv 2 ℝ ((PiLp 2 fun _ : Fin 4 => ℝ) × ℍ[ℝ])).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _ ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap
  refine (J.toContinuousLinearMap.contDiff.comp_contMDiff ha).contMDiffOn.congr fun z _ => ?_
  exact turn_eq k z.2 _

/-- The one-forms of the path as self-dual forms. -/
private theorem pathEquiv_apply_form (φ : ℝ → ℝ) (x : ℝ × Y) :
    ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => (φ τ • P.form (L.toFun τ), 0)) x =
      toLp 2 (toLp 2 (Fin.cons 0 fun i => φ x.1 * P.form (L.toFun x.1) x.2 i / 2), 0) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · exact Fin.cases rfl (fun _ => rfl) i
  · exact norm_eq_zero.1 ((norm_toSpinor _ _ _).trans norm_zero)

/-- **The one-forms of the lines between two others** with the weight `φ`, as self-dual forms on the
first one for other metrics. -/
theorem exists_formFamily (P : DataPath Y V) (t : V) : ∃ δ > 0, ∀ {s s'} (L L' : TimeLine s s')
    (h : L.bound = L'.bound), (∀ τ, ‖L.toFun τ - t‖ ≤ δ) → (∀ τ, ‖L'.toFun τ - t‖ ≤ δ) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ Q : (P.line L).Family ℝ,
        let f (M : TimeLine s s') :=
          ((P.comp M.contDiff).datum 0).pathEquiv (0, fun τ => (φ τ • P.form (M.toFun τ), 0))
        (∀ l x, ((Q.metric l).toFun x).PosDef) ∧
        (∀ l x, l = 0 ∨ L.bound < |x.1| → (Q.metric l).toFun x = 1 ∧ Q.form l x = f L x) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, ∃ F : (P.line (L.between L' h l)).Transport (P.line L),
          F.metric = Q.metric l ∧ F.rotation.IsSlight ∧ (∀ x, F.map x = x) ∧
          (∀ x, F.value x (Q.form l x) = f (L.between L' h l) x) ∧
          ∀ {q q'} (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
            (hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'),
            let W (M : TimeLine s s') := (P.comp M.contDiff).lineEnds (Q := P) rfl M.one_le_bound
              (fun τ hτ => congrArg P.frame (M.eq_left τ hτ))
              (fun τ hτ => congrArg P.frame (M.eq_right τ hτ)) hq hq'
            ∃ θ, F.IsFlat (W (L.between L' h l)) (W L) θ := by
  obtain ⟨δ, hδ, h1⟩ := P.exists_transports t
  refine ⟨δ, hδ, fun {s s'} L L' h hL hL' {φ} hφ hc => ?_⟩
  obtain ⟨G, R, hG, hR, hGp, hG1, hF⟩ := h1 L L' h hL hL'
  let w (l : ℝ) (x : ℝ × Y) : Fin 4 → ℝ :=
    Fin.cons 0 fun i => φ x.1 * P.form ((L.between L' h l).toFun x.1) x.2 i / 2
  have hw := contMDiff_between P h hφ
  let a (z : ℝ × (ℝ × Y)) (i : Fin 4) : ℝ :=
    ∑ j, PropertyP.valueTurn (R z.1 z.2) j i * w z.1 z.2 j
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 4 → ℝ) ∞ a :=
    contMDiff_pi_space.2 fun i z => contMDiffAt_finsetSum fun j _ =>
      (PropertyP.contMDiffAt_valueTurn (fun i k => hR i k z) j i).mul (contMDiff_pi_space.1 hw j z)
  have ha0 (l : ℝ) (x : ℝ × Y) : a (l, x) 0 = 0 := by
    simp [a, w, PropertyP.valueTurn, Fin.sum_univ_succ]
  have ha1 {l : ℝ} {x : ℝ × Y} (hx : R l x = 1) : a (l, x) = w l x := funext fun i => by
    simp [a, hx, valueTurn_one, Matrix.one_apply]
  let Q : (P.line L).Family ℝ :=
    { metric := G
      isSmoothFamily_metric := hG
      core := (Icc (-L.bound) L.bound ∪ tsupport φ) ×ˢ univ
      isCompact_core := (isCompact_Icc.union hc).prod isCompact_univ
      metric_eq_one := fun l x hx =>
        (hG1 l x (.inr (not_le.1 fun h2 => hx ⟨.inl (abs_le.1 h2), mem_univ _⟩))).1
      form := fun l x => toLp 2 (toLp 2 (a (l, x)), 0)
      contMDiffOn_form := contMDiffOn_read ha
      isForm := fun l x => ⟨ha0 l x, rfl⟩
      form_eq_zero := fun l x hx => by
        have h2 : φ x.1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h2 => hx ⟨.inr h2, mem_univ _⟩
        have h3 : w l x = 0 := funext (Fin.cases rfl fun i => by simp [w, h2])
        have h4 : a (l, x) = 0 := funext fun i => by simp [a, h3]
        exact ofLp_injective 2 (Prod.ext (ofLp_injective 2 h4) rfl)
      Index := PEmpty
      neckTerm := nofun
      coefficient := nofun
      contDiff_coefficient := nofun
      support_subset := nofun
      isSeparated := fun _ _ => .inr (.of_forall fun _ => nofun) }
  refine ⟨Q, hGp, fun l x hx => ⟨(hG1 l x hx).1, ?_⟩, fun l hl => ?_⟩
  · have h2 : (L.between L' h l).toFun x.1 = L.toFun x.1 := by
      show (1 - l) • L.toFun x.1 + l • L'.toFun x.1 = _
      rcases hx with rfl | hx
      · module
      · have h3 : L'.toFun x.1 = L.toFun x.1 := by
          rcases lt_abs.1 hx with h4 | h4
          · rw [L.eq_right _ h4, L'.eq_right _ (h ▸ h4)]
          · rw [L.eq_left _ (by linarith), L'.eq_left _ (by linarith)]
        rw [h3]
        module
    refine Eq.trans ?_ (pathEquiv_apply_form φ x).symm
    show (toLp 2 (toLp 2 (a (l, x)), 0) : PairSpace) = _
    rw [ha1 (hG1 l x hx).2]
    simp only [w, h2]
  · obtain ⟨F, hFm, hFV, hFs, hFx, hFf⟩ := hF l hl
    refine ⟨F, hFm, hFs, hFx, fun x => ?_, hFf⟩
    have h2 : R l x = F.rotation.matrix (F.map x) :=
      (congrArg (R l) (hFx x)).symm.trans (congrFun hFV (F.map x)).symm
    exact (congrArg (F.value x) (congrArg (fun B => (toLp 2 (toLp 2 fun i =>
      ∑ j, PropertyP.valueTurn B j i * w l x j, 0) : PairSpace)) h2)).trans
        ((value_sum F x (w l x)).trans (pathEquiv_apply_form φ x).symm)

/-- **A path between two moving cylinders** with the same ends: on the second one there are metrics
and forms which are those of the cylinders between the two. -/
theorem exists_path (P : DataPath Y V) (t : V) : ∃ δ > 0, ∀ {s s'} {L L' : TimeLine s s'} {ρ : ℝ}
    {m : ℕ}, L.bound = L'.bound → L.IsSlow t ρ m → L'.IsSlow t ρ m → ρ ≤ δ →
      ∃ (K : ℝ → TimeLine s s') (Q : (P.toLine L').bundle.Family ℝ), K 0 = L ∧
        (∀ l x, ((Q.metric l).toFun x).PosDef) ∧ Q.metric 1 = 1 ∧ Q.form 1 = 0 ∧
        (∀ l, ∀ x ∉ (P.toLine L').core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, (K l).bound = L.bound ∧ (K l).IsSlow t ρ (m + m) ∧
          ∃ (F : (P.toLine (K l)).bundle.Transport (P.toLine L').bundle) (θ : _),
            F.metric = Q.metric l ∧ F.rotation.IsSlight ∧ (∀ x, F.map x = x) ∧
            F.IsFlat (P.toLine (K l)).cylinders (P.toLine L').cylinders θ ∧
            ∀ x, F.value x ((P.toLine L').base x + Q.form l x) = (P.toLine (K l)).base x := by
  obtain ⟨δ, hδ, h1⟩ := P.exists_formFamily t
  refine ⟨δ, hδ, fun {s s' L L' ρ m} hb hL hL' hρ => ?_⟩
  obtain ⟨Q, hQp, hQ1, hF⟩ := h1 L' L hb.symm (fun τ => (hL'.norm_sub_le τ).trans hρ)
    (fun τ => (hL.norm_sub_le τ).trans hρ) L'.contDiff_baseWeight
      (.intro (isCompact_Icc (a := -(L'.bound + 22)) (b := L'.bound + 22)) fun τ hτ =>
        L'.baseWeight_eq_zero (not_lt.1 fun h => hτ (abs_le.1 h.le)))
  have h2 (l : ℝ) (x : ℝ × Y) : (P.toLine L').base x +
      (Q.form l x + (-1 : ℝ) • (P.toLine L').base x) = Q.form l x := by module
  have h3 {l : ℝ} {x : ℝ × Y} (hx : l = 0 ∨ L'.bound < |x.1|) :
      Q.form l x + (-1 : ℝ) • (P.toLine L').base x = 0 := by
    rw [(hQ1 l x hx).2, neg_one_smul]
    exact add_neg_cancel _
  refine ⟨fun l => L'.between L hb.symm (1 - l),
    (Q.comp (f := fun l : ℝ => 1 - l) (contDiff_const.sub contDiff_id)).addForm (b := fun _ => -1)
      contDiff_const (P.toLine L').isForm_base, ?_, fun l x => hQp (1 - l) x, ?_, ?_,
    fun l x hx => ?_, fun l hl => ?_⟩
  · simpa using TimeLine.between_one hb.symm
  · exact MetricFrame.Stretch.ext (funext fun x => (hQ1 _ x (.inl (sub_self 1))).1)
  · exact funext fun x => h3 (.inl (sub_self 1))
  · have h4 : L'.bound < |x.1| := not_le.1 fun h => hx ⟨abs_le.1 h, mem_univ _⟩
    exact ⟨(hQ1 _ x (.inr h4)).1, h3 (.inr h4)⟩
  · have h4 : 1 - l ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hl.2, sub_le_self 1 hl.1⟩
    obtain ⟨F, hFm, hFs, hFx, hFv, hFf⟩ := hF _ h4
    obtain ⟨θ, hθ⟩ := hFf (P.isTame s) (P.isTame s')
    exact ⟨hb.symm, hL'.between hL hb.symm h4, F, θ, hFm, hFs, hFx, hθ, fun x =>
      (congrArg (F.value x) (h2 _ x)).trans (hFv x)⟩

end DataPath

end FurtherProofs.MonopoleKnot
