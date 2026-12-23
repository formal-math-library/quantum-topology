/-
Perturbations on moving cylinders near the one-forms of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Levels.MovingEquation
import Canon.Lemmas.MonopoleFloer.Levels.NearSlopes
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# Near perturbations on moving cylinders

The monopole equations on a moving cylinder may be perturbed by maps of pairs on the slices near the
one-forms of the path of data.  Convex combinations of such perturbations are near these forms, too,
and small perturbations of the slices and small self-dual forms may be added.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isSmooth_pairs_line`: smooth pairs on moving cylinders.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearTerm.mono`: weaker bounds and more intervals.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearTerm.combine`: convex combinations.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearTerm.add`: one more small perturbation.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isNearTerm_add_of_subset`: one more small form.
* `FurtherProofs.MonopoleKnot.DataPath.exists_eq_pathEquiv`: self-dual forms.
* `FurtherProofs.MonopoleKnot.DataPath.isForm_form`: the one-forms of the path with a weight.
-/

open MonopoleFloer Set Manifold
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The perturbations of a family are smooth. -/
private theorem isSmooth_term (P : S.Family Λ) (l : Λ) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) : S.targets.IsSmooth (P.term l v) :=
  (MetricBundle.IsSmoothFamily.isSmooth (F := S.targets) (P.contMDiffOn_form ·) (mem_univ l)).add
    (MetricBundle.isSmooth_sum _ fun m => ((P.neckTerm m).isSmooth_term hv).const_smul _)

/-- Smooth values do not depend on the metric. -/
private theorem isSmooth_targets_stretch {G : T.Stretch} {f : M → PairSpace} :
    (S.stretch G).targets.IsSmooth f ↔ S.targets.IsSmooth f := by
  have h1 (k : T.Index) : (S.stretch G).targets.turn k = S.targets.turn k := rfl
  have h2 (k : T.Index) : (S.stretch G).targets.read k f = S.targets.read k f := by
    unfold MetricBundle.read
    rw [h1]
  exact forall_congr' fun k => iff_of_eq
    (congrArg (ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ · (T.source k)) (h2 k))

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {s s' : V} {L : TimeLine s s'}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {ρ : ℝ} {n n' : ℕ}

/-- **Smooth pairs on a moving cylinder** are smooth paths of functions and of pairs. -/
theorem isSmooth_pairs_line {z : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y)} :
    (P.line L).pairs.IsSmooth (((P.comp L.contDiff).datum 0).pathEquiv z) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => z.1 p.1 p.2) ∧
        IsSmoothFamily z.2 :=
  (SpincBundle.isSmooth_pairs_stretch (S := ((P.comp L.contDiff).datum 0).spinc)).trans
    (SliceDatum.isSmooth_path (D := (P.comp L.contDiff).datum 0))

private theorem isSmooth_targets_line {z : ℝ → MonopoleFloer.Field Y} :
    (P.line L).targets.IsSmooth (((P.comp L.contDiff).datum 0).pathEquiv (0, z)) ↔
      IsSmoothFamily z :=
  (isSmooth_targets_stretch (S := ((P.comp L.contDiff).datum 0).spinc)).trans
    ((SliceDatum.isSmooth_targets (D := (P.comp L.contDiff).datum 0)).trans
      ((SliceDatum.isSmooth_path (D := (P.comp L.contDiff).datum 0)).trans
        (and_iff_right contMDiff_const)))

/-- The values of a perturbation which is given by maps of pairs on the slices are smooth. -/
private theorem isSmoothField_of_term {Q : (P.line L).Family Λ} {l : Λ}
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ v, (P.line L).theory.IsField v → Q.term l v = ((P.comp L.contDiff).datum 0).pathEquiv
      (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
    (τ : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (p τ x) := by
  have h1 : (P.line L).pairs.IsSmooth
      (((P.comp L.contDiff).datum 0).pathEquiv (0, fun _ => x)) :=
    isSmooth_pairs_line.2 ⟨contMDiff_const, isSmoothFamily_const hx⟩
  have h2 : ∃ C, ∀ q, ‖((P.comp L.contDiff).datum 0).pathEquiv (0, fun _ => x) q‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range (hx.1.continuous.norm.add hx.2.continuous.norm)).bddAbove
    exact ⟨C, fun q => (SliceDatum.norm_pathEquiv_zero_le _ _ q).trans (hC ⟨q.2, rfl⟩)⟩
  have h3 := isSmooth_term Q l h1
  rw [hp _ ⟨h1, h2⟩] at h3
  have h5 := isSmooth_targets_line.1 h3
  have h6 : (P.comp L.contDiff).slice (((P.comp L.contDiff).datum 0).pathEquiv (0, fun _ => x)) =
    fun _ => x := congrArg Prod.snd (((P.comp L.contDiff).datum 0).pathEquiv.symm_apply_apply _)
  rw [h6] at h5
  have h' : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (τ, y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨h5.1.comp h', h5.2.comp h'⟩

/-- Weaker bounds and more intervals. -/
theorem IsNearTerm.mono {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace}
    (h : P.IsNearTerm L q q' ρ n T) {ρ' : ℝ} (hρ : ρ ≤ ρ') (hn : n ≤ n') :
    P.IsNearTerm L q q' ρ' n' T := by
  obtain ⟨p, hp, hpn, k, hk, hk', hkk⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨p, hp, fun τ x hx => (hpn τ x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity)),
    Fin.append k fun _ : Fin m => 0, fun a ha => hk a fun i => ?_, fun b hb => hk' b fun i => ?_,
    fun a b hab ht => hkk a b hab fun i => ?_⟩
  exacts [by simpa using ha (Fin.castAdd m i), by simpa using hb (Fin.castAdd m i),
    by simpa using ht (Fin.castAdd m i)]

private theorem pathEquiv_smul_add (D : SliceDatum) (a b : ℝ)
    (z z' : ℝ → MonopoleFloer.Field D.Slice) : (fun x => a • D.pathEquiv (0, z) x +
      b • D.pathEquiv (0, z') x) = D.pathEquiv (0, fun τ => a • z τ + b • z' τ) := by
  have h1 := map_add D.pathLinear (a • (0, z)) (b • (0, z'))
  rw [map_smul, map_smul] at h1
  refine h1.symm.trans (congrArg D.pathEquiv (Prod.ext ?_ rfl))
  show a • (0 : ℝ → D.Slice → ℝ) + b • (0 : ℝ → D.Slice → ℝ) = 0
  rw [smul_zero, smul_zero, add_zero]

private theorem pathEquiv_add (D : SliceDatum) (z z' : ℝ → MonopoleFloer.Field D.Slice) :
    (fun x => D.pathEquiv (0, z) x + D.pathEquiv (0, z') x) =
      D.pathEquiv (0, fun τ => z τ + z' τ) := by
  simpa only [one_smul] using pathEquiv_smul_add D 1 1 z z'

/-- **Convex combinations** of perturbations near those of the path are near them. -/
theorem IsNearTerm.combine {Q : (P.line L).Family Λ} {Q' : (P.line L).Family Λ'} {l : Λ} {l' : Λ'}
    (h : P.IsNearTerm L q q' ρ n (Q.term l)) (h' : P.IsNearTerm L q q' ρ n' (Q'.term l')) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : P.IsNearTerm L q q' ρ (n + n') fun v x =>
      (1 - c) • Q.term l v x + c • Q'.term l' v x := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨p, hp, hpn, k, hk, hk', hkk⟩ := h
  obtain ⟨p', hp', hpn', k', hl, hl', hll⟩ := h'
  have h0 (x : MonopoleFloer.Field Y) : (1 - c) • x + c • x = x := by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine ⟨fun τ x => (1 - c) • p τ x + c • p' τ x, fun v hv => ?_, fun τ x hx => ?_,
    Fin.append k k', fun a ha => ?_, fun b hb => ?_, fun a b hab ht => ?_⟩
  · exact (congrArg₂ (fun a b : ℝ × Y → PairSpace => fun x => (1 - c) • a x + c • b x)
      (hp v hv) (hp' v hv)).trans (pathEquiv_smul_add
        ((P.comp L.contDiff).datum 0) (1 - c) c _ _)
  · have he := P.isLocalFrameOn (L.toFun τ)
    have hb : IsSmoothField ((P.form (L.toFun τ), 0) : MonopoleFloer.Field Y) :=
      P.isSmoothField_form _
    have h1 := isSmoothField_of_term hp τ hx
    have h2 := isSmoothField_of_term hp' τ hx
    have h3 : IsSmoothField (p τ x - (P.form (L.toFun τ), 0)) := ⟨h1.1.sub hb.1, h1.2.sub hb.2⟩
    have h4 : IsSmoothField (p' τ x - (P.form (L.toFun τ), 0)) := ⟨h2.1.sub hb.1, h2.2.sub hb.2⟩
    have h5 : (1 - c) • p τ x + c • p' τ x - (P.form (L.toFun τ), 0) =
        (1 - c) • (p τ x - (P.form (L.toFun τ), 0)) + c • (p' τ x - (P.form (L.toFun τ), 0)) := by
      nth_rw 1 [← h0 (P.form (L.toFun τ), 0)]
      rw [smul_sub, smul_sub]
      abel
    have h6 := fieldNorm_add_le he 0 (isSmoothField_smul h3 (1 - c)) (isSmoothField_smul h4 c)
    rw [fieldNorm_smul he 0 h3, fieldNorm_smul he 0 h4, abs_of_nonneg (sub_nonneg.2 hc.2),
      abs_of_nonneg hc.1] at h6
    have h7 := mul_le_mul_of_nonneg_left (hpn τ x hx) (sub_nonneg.2 hc.2)
    have h8 := mul_le_mul_of_nonneg_left (hpn' τ x hx) hc.1
    refine (congrArg (fieldNorm (P.frame (L.toFun τ)) 0) h5).trans_le (h6.trans ?_)
    linarith
  · have h1 := hk a fun i => by simpa using ha (Fin.castAdd n' i)
    have h2 := hl a fun i => by simpa using ha (Fin.natAdd n i)
    exact ⟨h1.1, fun τ hτ => ⟨(h1.2 τ hτ).1, funext fun x => (congrArg₂ (fun f g => (1 - c) • f x +
      c • g x) (h1.2 τ hτ).2 (h2.2 τ hτ).2).trans (h0 _)⟩⟩
  · have h1 := hk' b fun i => by simpa using hb (Fin.castAdd n' i)
    have h2 := hl' b fun i => by simpa using hb (Fin.natAdd n i)
    exact ⟨h1.1, fun τ hτ => ⟨(h1.2 τ hτ).1, funext fun x => (congrArg₂ (fun f g => (1 - c) • f x +
      c • g x) (h1.2 τ hτ).2 (h2.2 τ hτ).2).trans (h0 _)⟩⟩
  · obtain ⟨u, r, h1⟩ := hkk a b hab fun i => by simpa using ht (Fin.castAdd n' i)
    obtain ⟨u', r', h2⟩ := hll a b hab fun i => by simpa using ht (Fin.natAdd n i)
    obtain rfl : u = u' := (h1.2 a (left_mem_Icc.2 hab)).1.symm.trans
      (h2.2 a (left_mem_Icc.2 hab)).1
    exact ⟨u, (1 - c) • r + c • r', isTame_add (P.datum u).contMDiff_field (P.datum u).field_ne_zero
      (h1.1.smul _) (h2.1.smul _), fun τ hτ => ⟨(h1.2 τ hτ).1, funext fun x => congrArg₂
        (fun f g => (1 - c) • f x + c • g x) (h1.2 τ hτ).2 (h2.2 τ hτ).2⟩⟩

private theorem eq_pathEquiv (D : SliceDatum) {φ : ℝ × D.Slice → PairSpace}
    (h : ∀ x, (φ x).fst 0 = 0 ∧ (φ x).snd = 0) :
    φ = D.pathEquiv (0, fun τ => (fun y i => 2 * (φ (τ, y)).fst i.succ, 0)) := by
  have h0 (y : D.Slice) : toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 y = 0 :=
    norm_eq_zero.1 ((norm_toSpinor _ _ _).trans norm_zero)
  funext x
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ((h x).2.trans (h0 x.2).symm))
  refine Fin.cases (h x).1 (fun i => ?_) i
  exact (mul_div_cancel_left₀ _ two_ne_zero).symm

/-- **A self-dual form on a moving cylinder** is a path of one-forms on the slices. -/
theorem exists_eq_pathEquiv {φ : ℝ × Y → PairSpace} (hφ : (P.line L).IsForm φ) :
    ∃ w : ℝ → Y → Fin 3 → ℝ,
      φ = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => (w τ, 0)) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) ∧
          ∀ τ y, ‖w τ y‖ ≤ 2 * ‖φ (τ, y)‖ := by
  have h1 := eq_pathEquiv ((P.comp L.contDiff).datum 0) hφ.eq_zero
  refine ⟨fun τ y i => 2 * (φ (τ, y)).fst i.succ, h1, ?_, fun τ y => ?_⟩
  · have h2 := hφ.isSmooth
    rw [h1] at h2
    exact (isSmooth_targets_line.1 h2).1
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [norm_mul, Real.norm_two]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans (WithLp.norm_fst_le _ _))
      two_pos.le

/-- **One more small perturbation** of the slices, which acts during `k` intervals of length one, is
allowed. -/
theorem IsNearTerm.add {Q : (P.line L).Family Λ} {l : Λ} (h : P.IsNearTerm L q q' ρ n (Q.term l))
    {r : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {ε : ℝ}
    (hr : ∀ τ x, IsSmoothField x → IsSmoothField (r τ x) ∧
      P.IsNearForm (L.toFun τ) ε x ((P.form (L.toFun τ), 0) + r τ x)) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ τ, (∀ i, a i + 1 < τ ∨ τ < a i) → r τ = 0)
    {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace}
    (hT : ∀ v, (P.line L).theory.IsField v → T v = fun x => Q.term l v x +
      ((P.comp L.contDiff).datum 0).pathEquiv
        (0, fun τ => r τ ((P.comp L.contDiff).slice v τ)) x) :
    P.IsNearTerm L q q' (ρ + ε) (n + k) T := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨p, hp, hpn, b, hb, hb', hbb⟩ := h
  have h5 {τ : ℝ} (hτ : ∀ i, a i + 1 < τ ∨ τ < a i) : (fun x => p τ x + r τ x) = p τ := by
    rw [ha τ hτ]
    exact funext fun x => add_zero _
  refine ⟨fun τ x => p τ x + r τ x, fun v hv => ?_, fun τ x hx => ?_,
    Fin.append b a, fun c hc => ?_, fun c hc => ?_, fun c d hcd ht => ?_⟩
  · exact (hT v hv).trans ((funext fun x => congrArg (· + _) (congrFun (hp v hv) x)).trans
      (pathEquiv_add ((P.comp L.contDiff).datum 0) _ _))
  · have he := P.isLocalFrameOn (L.toFun τ)
    have h6 := isSmoothField_of_term hp τ hx
    have hb := P.isSmoothField_form (L.toFun τ)
    have h7 := fieldNorm_add_le he 0 (x := p τ x - (P.form (L.toFun τ), 0)) (y := r τ x)
      ⟨h6.1.sub hb.1, h6.2.sub hb.2⟩ (hr τ x hx).1
    have h8 := (hr τ x hx).2
    have h9 := hpn τ x hx
    change fieldNorm (P.frame (L.toFun τ)) 0 _ ≤ _ at h8 h9 ⊢
    rw [add_sub_cancel_left] at h8
    rw [add_sub_right_comm, add_mul]
    exact h7.trans (add_le_add h9 h8)
  · have h6 := hb c fun i => by simpa using hc (Fin.castAdd k i)
    have h7 (i : Fin k) : c < a i := by simpa using hc (Fin.natAdd n i)
    exact ⟨h6.1, fun τ hτ => ⟨(h6.2 τ hτ).1, (h5 fun i => .inr (lt_of_le_of_lt hτ (h7 i))).trans
      (h6.2 τ hτ).2⟩⟩
  · have h6 := hb' c fun i => by simpa using hc (Fin.castAdd k i)
    have h7 (i : Fin k) : a i + 1 < c := by simpa using hc (Fin.natAdd n i)
    exact ⟨h6.1, fun τ hτ => ⟨(h6.2 τ hτ).1, (h5 fun i => .inl (lt_of_lt_of_le (h7 i) hτ)).trans
      (h6.2 τ hτ).2⟩⟩
  · obtain ⟨u, r, h6⟩ := hbb c d hcd fun i => by simpa using ht (Fin.castAdd k i)
    have h7 (i : Fin k) : a i + 1 < c ∨ d < a i := by simpa using ht (Fin.natAdd n i)
    exact ⟨u, r, h6.1, fun τ hτ => ⟨(h6.2 τ hτ).1, (h5 fun i => (h7 i).imp
      (lt_of_lt_of_le · hτ.1) (lt_of_le_of_lt hτ.2 ·)).trans (h6.2 τ hτ).2⟩⟩

/-- **One more small form**, which acts during `k` intervals of length one, is allowed. -/
theorem exists_isNearTerm_add_of_subset (P : DataPath Y V) (t : V) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s s' : V} {L : TimeLine s s'}, (∀ τ, ‖L.toFun τ - t‖ ≤ δ) → ∀ {q q' ρ n}
      {Q : (P.line L).Family Λ} {l}, P.IsNearTerm L q q' ρ n (Q.term l) →
        ∀ {φ : ℝ × Y → PairSpace} {a : Fin k → ℝ}, (P.line L).IsForm φ →
          tsupport φ ⊆ (⋃ i, Icc (a i) (a i + 1)) ×ˢ univ → (∀ x, ‖φ x‖ ≤ δ) →
            P.IsNearTerm L q q' (ρ + ε) (n + k) fun v x => Q.term l v x + φ x := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ, hδ, h1⟩ := P.exists_fieldNorm_transfer_le t
  set m := √((frameVolume (P.frame t)).real univ)
  have h2 (s : V) : fieldNorm (P.frame s) 0 ((0, fun _ => 1) : MonopoleFloer.Field Y) =
      √((frameVolume (P.frame s)).real univ) := by
    rw [← Real.sqrt_sq (show 0 ≤ fieldNorm (P.frame s) 0 _ from Real.sqrt_nonneg _),
      fieldNorm_zero_sq]
    simp
  have h3 {s : V} (hs : ‖s - t‖ ≤ δ) : √((frameVolume (P.frame s)).real univ) ≤ 2 * m := by
    have h4 := (h1 s hs ((0, fun _ => 1) : MonopoleFloer.Field Y)
      ⟨contMDiff_const, contMDiff_const⟩).2
    have h5 : P.transfer s t ((0, fun _ => 1) : MonopoleFloer.Field Y) = (0, fun _ => 1) :=
      Prod.ext (funext fun y => Matrix.mulVec_zero
        (frameMatrix (P.isLocalFrameOn s) (P.frame t) y)) rfl
    rwa [h5, h2, h2] at h4
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  refine ⟨min δ (ε / (8 * m + 1)), lt_min hδ (by positivity), fun {s s' L} hL {q q' ρ n Q l} h
    {φ a} hφ ha hφδ => ?_⟩
  obtain ⟨w, hw, hws, hwφ⟩ := exists_eq_pathEquiv hφ
  have hws (τ : ℝ) : IsSmoothField ((w τ, 0) : MonopoleFloer.Field Y) :=
    ⟨hws.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  refine h.add (r := fun τ _ => (w τ, 0)) (a := a) (fun τ x _ => ⟨hws τ, ?_⟩) (fun τ hτ => ?_)
    fun v _ => congrArg (fun f : ℝ × Y → PairSpace => fun x => Q.term l v x + f x) hw
  · have h9 : fieldNorm (P.frame (L.toFun τ)) 0 (w τ, 0) ≤ 2 *
        √((frameVolume (P.frame (L.toFun τ))).real univ) * (2 * (ε / (8 * m + 1))) :=
      SliceDatum.fieldNorm_zero_le_of_forall_norm_le (D := P.datum (L.toFun τ)) (hws τ)
        (by positivity) fun y => ⟨(hwφ τ y).trans (mul_le_mul_of_nonneg_left
          ((hφδ _).trans (min_le_right _ _)) two_pos.le), norm_zero.trans_le (by positivity)⟩
    have h10 := h3 ((hL τ).trans (min_le_left _ _))
    have h11 : (8 * m + 1) * (ε / (8 * m + 1)) = ε := mul_div_cancel₀ _ (by positivity)
    have h12 : 0 < ε / (8 * m + 1) := by positivity
    have h13 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame (L.toFun τ))) := Real.sqrt_nonneg _
    refine (congrArg (fieldNorm (P.frame (L.toFun τ)) 0) (add_sub_cancel_left _ _)).trans_le ?_
    change _ ≤ ε * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame (L.toFun τ))) + 1)
    nlinarith
  · have h4 : w τ = 0 := funext fun y => norm_le_zero_iff.1 <| by
      have h5 : φ (τ, y) = 0 := image_eq_zero_of_notMem_tsupport fun h5 =>
        have ⟨i, hi⟩ := mem_iUnion.1 (ha h5).1
        (hτ i).elim hi.2.not_gt hi.1.not_gt
      exact (hwφ τ y).trans_eq (by rw [h5, norm_zero, mul_zero])
    rw [h4]
    rfl

/-- One more small form, which acts for a time of length one, is allowed. -/
theorem exists_isNearTerm_add (P : DataPath Y V) (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ {s s' : V} {L : TimeLine s s'}, (∀ τ, ‖L.toFun τ - t‖ ≤ δ) → ∀ {q q' ρ n}
      {Q : (P.line L).Family Λ} {l}, P.IsNearTerm L q q' ρ n (Q.term l) → ∀ {φ : ℝ × Y → PairSpace}
        {a : ℝ}, (P.line L).IsForm φ → tsupport φ ⊆ Icc a (a + 1) ×ˢ univ → (∀ x, ‖φ x‖ ≤ δ) →
          P.IsNearTerm L q q' (ρ + ε) (n + 1) fun v x => Q.term l v x + φ x := by
  obtain ⟨δ, hδ, h⟩ := P.exists_isNearTerm_add_of_subset (Λ := Λ) t 1 hε
  exact ⟨δ, hδ, fun hL _ _ _ _ _ _ hQ _ a hφ ha => h hL hQ (a := fun _ => a) hφ
    (by rwa [iUnion_const])⟩

/-- **The one-forms of the path** with a weight of compact support are self-dual forms on the moving
cylinder. -/
theorem isForm_form (P : DataPath Y V) (L : TimeLine s s') {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : (P.line L).IsForm
      (((P.comp L.contDiff).datum 0).pathEquiv (0, fun τ => (φ τ • P.form (L.toFun τ), 0))) where
  isSmooth := isSmooth_targets_line.2
    ⟨(hφ.contMDiff.comp contMDiff_fst).smul (P.comp L.contDiff).contMDiff_form, contMDiff_const⟩
  hasCompactSupport := .intro (hc.isCompact.prod isCompact_univ) fun p hp => by
    have h1 : φ p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩
    refine norm_le_zero_iff.1 ((SliceDatum.norm_pathEquiv_zero_le _ _ p).trans_eq ?_)
    exact (congrArg (‖· • P.form (L.toFun p.1) p.2‖ + ‖(0 : ℍ[ℝ])‖) h1).trans (by simp)
  eq_zero p := ⟨rfl, norm_eq_zero.1 ((norm_toSpinor _ _ _).trans norm_zero)⟩

end FurtherProofs.MonopoleKnot.DataPath
