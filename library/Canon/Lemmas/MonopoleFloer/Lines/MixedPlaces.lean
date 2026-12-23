/-
Trajectories for combinations of late paths of perturbations that move at two places.
-/
import Canon.Lemmas.MonopoleFloer.Lines.BlendLimits
import Canon.Lemmas.MonopoleFloer.Lines.FamilyCorrection
import Canon.Lemmas.MonopoleFloer.Lines.LateFamilies
import Canon.Lemmas.MonopoleFloer.Lines.TwoPlaces

/-!
# Combinations of late paths that move at two places

Exact one-forms depend on a parameter and on the time. Two sequences of paths of perturbations tend
to the lines for two parameters, and then, at a late time, the first one makes a step to the second
line. Their combinations move at the same places, and they tend to a line of the family there.

## Main results

* `FurtherProofs.MonopoleKnot.isTameFamily_two_forms`: one-forms that move at two places.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_le_mixedPath`: the combinations are near
  one-forms of the family.
* `FurtherProofs.MonopoleKnot.DataPath.isTwoPlaceSequence_mixedPath`: trajectories for them.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {A B : V → ℝ → Y → Fin 3 → ℝ} (hA : IsSmoothFunctionFamily fun p : V × ℝ => A p.1 p.2)
  (hB : IsSmoothFunctionFamily fun p : V × ℝ => B p.1 p.2) {S : ℝ} (hS : 0 ≤ S)
  (hA0 : ∀ v, (∀ t ≤ -S, A v t = A v (-S)) ∧ ∀ t ≥ S, A v t = A v S)
  (hB0 : ∀ v, (∀ t ≤ -S, B v t = B v (-S)) ∧ ∀ t ≥ S, B v t = B v S) {r : ℕ → V} {r₀ : V}
  (hr : Tendsto r atTop (𝓝 r₀)) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
include hu hu0 hA hB hS hA0 hB0 hr hc

/-- One-forms that move near the time zero and near late times `c n` are tame, also when they are
seen from these times. -/
theorem isTameFamily_two_forms :
    (IsTameFamily he u ⊤ fun n t _ => (A (r n) t + B (r n) (t - c n), 0)) ∧
      IsTameFamily he u ⊤ fun n t _ => (A (r n) (t + c n) + B (r n) t, 0) := by
  have h1 := isTameFamily_form_of_eq (he := he) (m := ⊤) hu hu0 hr hA hS (fun n => (hA0 _).1)
    fun n => (hA0 _).2
  have h2 := isTameFamily_form_of_eq (he := he) (m := ⊤) hu hu0 hr hB hS (fun n => (hB0 _).1)
    fun n => (hB0 _).2
  have h3 (t : ℝ) {A : V → ℝ → Y → Fin 3 → ℝ}
      (hA : IsSmoothFunctionFamily fun p : V × ℝ => A p.1 p.2) :
      IsTameFamily he u ⊤ fun n _ _ => (A (r n) t, 0) :=
    isTameFamily_form_of_eq (he := he) (m := ⊤) hu hu0 hr (b := fun v _ => A v t)
      (ContMDiff.comp (g := fun p : (V × ℝ) × Y => A p.1.1 p.1.2 p.2) hA
        (((contDiff_fst (E := V) (F := ℝ)).prodMk (contDiff_const (c := t))).contMDiff.comp
          contMDiff_fst |>.prodMk contMDiff_snd)) hS (fun _ _ _ => rfl) fun _ _ _ => rfl
  have h4 : IsTameFamily he u ⊤ fun n t _ => (B (r n) (t - c n), 0) :=
    h2.shift_of_eventually_eq (c := fun n => -c n) (h3 (-S) hB) fun a b => by
      filter_upwards [hc.eventually_ge_atTop (b + S)] with n hn t ht
      rw [(hB0 _).1 _ (by linarith [ht.2])]
  have h5 : IsTameFamily he u ⊤ fun n t _ => (A (r n) (t + c n), 0) :=
    h1.shift_of_eventually_eq (h3 S hA) fun a b => by
      filter_upwards [hc.eventually_ge_atTop (S - a)] with n hn t ht
      rw [(hA0 _).2 _ (by linarith [ht.1])]
  have h6 := h1.add hu hu0 h4
  have h7 := h5.add hu hu0 h2
  simp only [Prod.mk_add_mk, add_zero] at h6 h7
  exact ⟨h6, h7⟩

end

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

section Correction

variable {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} (hΞ : IsSmoothFunctionFamily fun p : ℝ × ℝ => Ξ p.1 p.2)
  {S : ℝ} (hS : 0 ≤ S) (hΞS : ∀ u, (∀ t ≤ -S, Ξ u t = Ξ u (-S)) ∧ ∀ t ≥ S, Ξ u t = Ξ u S)
include hΞ hS hΞS

/-- The corrections are tame, near both places. -/
theorem isTameFamily_familyCorrection [MeasurableSpace Y] [BorelSpace Y] {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (u u' : ℝ) :
    IsTameFamily (P.isLocalFrameOn s) (P.datum s).field ⊤
        (fun n t _ => (familyCorrection P s Ξ S (c n) u u' (r n) t, 0)) ∧
      IsTameFamily (P.isLocalFrameOn s) (P.datum s).field ⊤
        fun n t _ => (familyCorrection P s Ξ S (c n) u u' (r n) (t + c n), 0) := by
  let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
  let χ := smoothTransition
  have hχ : ContDiff ℝ ∞ χ := smoothTransition.contDiff
  let A (r t : ℝ) : Y → Fin 3 → ℝ := w (r * (u' - u) + u) t - (r • (w u' t - w u t) + w u t)
  let D (v t : ℝ) : Y → Fin 3 → ℝ := w (v + χ t * (u' - v)) S - w v S
  let B (r t : ℝ) : Y → Fin 3 → ℝ := D (r * (u' - u) + u) t - (r • (D u' t - D u t) + D u t)
  have hw {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) :
      IsSmoothFunctionFamily fun p => w (g p).1 (g p).2 :=
    (isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hΞ).comp_left hg
  have hlin {f g h : ℝ × ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f)
      (hg : IsSmoothFunctionFamily g) (hh : IsSmoothFunctionFamily h) :
      IsSmoothFunctionFamily fun p => h p - (p.1 • (g p - f p) + f p) :=
    ContMDiff.sub hh (((contDiff_fst.contMDiff.comp contMDiff_fst).smul (hg.sub hf)).add hf)
  have hA : IsSmoothFunctionFamily fun p : ℝ × ℝ => A p.1 p.2 :=
    hlin (hw (g := fun p => (u, p.2)) (by fun_prop)) (hw (g := fun p => (u', p.2)) (by fun_prop))
      (hw (g := fun p => (p.1 * (u' - u) + u, p.2)) (by fun_prop))
  have hD {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : IsSmoothFunctionFamily fun p => D (g p) p.2 :=
    ContMDiff.sub (hw (g := fun p => (g p + χ p.2 * (u' - g p), S)) (by fun_prop))
      (hw (g := fun p => (g p, S)) (by fun_prop))
  have hB : IsSmoothFunctionFamily fun p : ℝ × ℝ => B p.1 p.2 :=
    hlin (hD (by fun_prop)) (hD (by fun_prop)) (hD (g := fun p => p.1 * (u' - u) + u) (by fun_prop))
  have hA0 (v : ℝ) : (∀ t ≤ -(S + 1), A v t = A v (-(S + 1))) ∧
      ∀ t ≥ S + 1, A v t = A v (S + 1) := by
    have h1 (u : ℝ) {t : ℝ} (ht : t ≤ -(S + 1)) : w u t = w u (-S) := by
      simp only [w, (hΞS u).1 t (by linarith)]
    have h2 (u : ℝ) {t : ℝ} (ht : t ≥ S + 1) : w u t = w u S := by
      simp only [w, (hΞS u).2 t (by linarith)]
    exact ⟨fun t ht => by simp only [A, h1 _ ht, h1 _ le_rfl],
      fun t ht => by simp only [A, h2 _ ht, h2 _ le_rfl]⟩
  have hB0 (v : ℝ) : (∀ t ≤ -(S + 1), B v t = B v (-(S + 1))) ∧
      ∀ t ≥ S + 1, B v t = B v (S + 1) := by
    have h1 {t : ℝ} (ht : t ≤ -(S + 1)) : χ t = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    have h2 {t : ℝ} (ht : t ≥ S + 1) : χ t = 1 :=
      smoothTransition.one_of_one_le (by linarith)
    exact ⟨fun t ht => by simp only [B, D, h1 ht, h1 le_rfl],
      fun t ht => by simp only [B, D, h2 ht, h2 le_rfl]⟩
  have h1 := isTameFamily_two_forms (he := P.isLocalFrameOn s) (P.datum s).contMDiff_field
    (P.datum s).field_ne_zero hA hB (by linarith) hA0 hB0 hr hc
  have h2 (n : ℕ) (t : ℝ) : familyCorrection P s Ξ S (c n) u u' (r n) t =
      A (r n) t + B (r n) (t - c n) := by
    simp only [familyCorrection, twoPlaceForm, A, B, D, w, TimeLine.step, smul_eq_mul,
      AffineMap.lineMap_apply_module', χ]
    module
  simpa only [h2, add_sub_cancel_right] using h1

end Correction

section Mixtures

variable {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {w : ℝ → ℝ → Y → Fin 3 → ℝ}
  (hw : w = fun u t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t))
  {X X' : ℕ → (P.datum s).LabelledDatum lab a} {u u' S S' : ℝ} {c : ℕ → ℝ}
  {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsPlaceSequence X X' (w u) (fun t => w ((TimeLine.step u u').toFun t) S) S' c p)
  (hp' : IsPlaceSequence X X' (w u') (fun _ => w u' S) S' c p')
  {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ n, 0 < η n)
include hw hp hp' hη hη0

/-- **The combinations of two place sequences** are near one-forms of the family. -/
theorem eventually_le_mixedPath [MeasurableSpace Y] [BorelSpace Y]
    (hΞ : IsSmoothFunctionFamily fun p : ℝ × ℝ => Ξ p.1 p.2) (hS' : 0 ≤ S') {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ, IsSmallForm (P.frame s) (η n) (fun _ : Fin 1 => 0) ζ →
      ∀ t x, IsSmoothField x → fieldNorm (P.frame s) 0 (mixedPath (p n) (p' n) r
        (familyCorrection P s Ξ S (c n) u u' r + ζ) t x -
          (twoPlaceForm P s Ξ S (c n) (AffineMap.lineMap u u' r) u' t, 0)) ≤
            ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) := by
  borelize Y
  have he := P.isLocalFrameOn s
  have hs (u t : ℝ) : IsSmoothField ((w u t, 0) : MonopoleFloer.Field Y) := by
    subst hw
    exact ⟨(isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hΞ).contMDiff (u, t),
      contMDiff_const⟩
  filter_upwards [hp.eventually_le (half_pos hρ), hp'.eventually_le (half_pos hρ),
    hη.eventually_le_const (half_pos hρ)] with n h1 h2 h3 r hr ζ hζ t x hx
  set K := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have h4 : (TimeLine.step u u').toFun (-S') = u := by
    simp [TimeLine.step, smoothTransition.zero_of_nonpos (neg_nonpos.2 hS')]
  specialize h1 t x hx
  specialize h2 t x hx
  rw [h4] at h1
  rw [add_sub_cancel_right] at h2
  have h5 : mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ) t x -
      (twoPlaceForm P s Ξ S (c n) (AffineMap.lineMap u u' r) u' t, 0) =
      (1 - r) • (p n t x - (w u t + w ((TimeLine.step u u').toFun (t - c n)) S - w u S, 0)) +
        r • (p' n t x - (w u' t, 0)) + (ζ t, 0) := by
    have h5 : (TimeLine.step u' u').toFun (t - c n) = u' := by simp [TimeLine.step]
    refine Prod.ext ?_ ?_
    · simp only [mixedPath, familyCorrection, twoPlaceForm, hw, h5, Prod.fst_add, Prod.fst_sub,
        Prod.smul_fst, Pi.add_apply, AffineMap.lineMap_apply_module]
      module
    · simp only [mixedPath, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, sub_zero, add_zero]
  have hps {X X' : ℕ → (P.datum s).LabelledDatum lab a} {w w' : ℝ → Y → Fin 3 → ℝ}
      {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hp : IsPlaceSequence X X' w w' S' c p) : IsSmoothField (p n t x) :=
    isSmoothField_slice (hp.isTameFamily.smooth n _ (isSmoothFamily_const hx)) t
  have h6 : IsSmoothField
      (p n t x - (w u t + w ((TimeLine.step u u').toFun (t - c n)) S - w u S, 0)) :=
    isSmoothField_sub (hps hp)
      ⟨((hs u t).1.add (hs _ S).1).sub (hs u S).1, contMDiff_const⟩
  have h7 : IsSmoothField (p' n t x - (w u' t, 0)) := isSmoothField_sub (hps hp') (hs u' t)
  have h8 : IsSmoothField ((ζ t, 0) : MonopoleFloer.Field Y) :=
    ⟨hζ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  have h9 : fieldNorm (P.frame s) 0 (ζ t, 0) ≤ η n := by
    have h9 := hζ.fieldNorm_timeDeriv_le 0 0 t (by simpa using (hη0 n).le)
    simpa only [timeDeriv, iteratedDeriv_zero] using h9
  rw [h5]
  refine (fieldNorm_add_le he 0 (isSmoothField_add_smul
    (isSmoothField_smul h6 _) h7 _) h8).trans ?_
  refine (add_le_add (fieldNorm_add_le he 0 (isSmoothField_smul h6 _) (isSmoothField_smul h7 _))
    h9).trans ?_
  rw [fieldNorm_smul he 0 h6, fieldNorm_smul he 0 h7, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.2 hr.2)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr.2))
    (mul_le_mul_of_nonneg_left h2 hr.1)) h3).trans ?_
  change (1 - r) * (ρ / 2 * K) + r * (ρ / 2 * K) + ρ / 2 ≤ ρ * K
  linarith [le_mul_of_one_le_right (half_pos hρ).le hK]

/-- **Trajectories for combinations of two place sequences** move at two places. -/
theorem isTwoPlaceSequence_mixedPath [MeasurableSpace Y] [BorelSpace Y]
    (hΞ : IsSmoothFunctionFamily fun p : ℝ × ℝ => Ξ p.1 p.2) (hS : 0 ≤ S) (hSS : S ≤ S')
    (hΞS : ∀ u, (∀ t ≤ -S, Ξ u t = Ξ u (-S)) ∧ ∀ t ≥ S, Ξ u t = Ξ u S) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (hψ1 : ∀ n, 0 ≤ c (ψ n) ∧ η (ψ n) ≤ 1) {r : ℕ → ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr1 : ∀ n, r n ∈ Icc (0 : ℝ) 1) {ζ : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hζ : ∀ n, IsSmallForm (P.frame s) (η (ψ n)) (fun _ : Fin 1 => 0) (ζ n)) {E : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field (mixedPath (p (ψ n))
      (p' (ψ n)) (r n) (familyCorrection P s Ξ S (c (ψ n)) u u' (r n) + ζ n)) univ (z n))
    (hzE : ∀ n a b, a ≤ b →
      ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) :
    (P.datum s).IsTwoPlaceSequence (w (AffineMap.lineMap u u' r₀))
      (fun t => w ((TimeLine.step (AffineMap.lineMap u u' r₀) u').toFun t) S) (S' + 2) E
      (fun n => c (ψ n)) (fun n => mixedPath (p (ψ n)) (p' (ψ n)) (r n)
        (familyCorrection P s Ξ S (c (ψ n)) u u' (r n) + ζ n)) z := by
  borelize Y
  let v : (x : Y) → TangentSpace (𝓡 3) x := (P.datum s).field
  have hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) Y) := (P.datum s).contMDiff_field
  have hu0 : ∀ x, v x ≠ 0 := (P.datum s).field_ne_zero
  have hc := hp.tendsto_atTop.comp hψ
  have hr' : Tendsto (fun n => 1 - r n) atTop (𝓝 (1 - r₀)) := hr.const_sub 1
  have key {a b : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (ha : IsTameFamily (P.isLocalFrameOn s) v ⊤ a)
      (hb : IsTameFamily (P.isLocalFrameOn s) v ⊤ b) {f g : ℕ → ℝ → Y → Fin 3 → ℝ}
      (hf : IsTameFamily (P.isLocalFrameOn s) v ⊤ fun n t _ => (f n t, 0))
      (hg : IsTameFamily (P.isLocalFrameOn s) v ⊤ fun n t _ => (g n t, 0)) :
      IsTameFamily (P.isLocalFrameOn s) v ⊤
        fun n t x => (1 - r n) • a n t x + r n • b n t x + (f n t + g n t, 0) := by
    have h1 := ((ha.smul_of_tendsto hu hu0 hr').add hu hu0 (hb.smul_of_tendsto hu hu0 hr)).add hu
      hu0 (hf.add hu hu0 hg)
    simpa only [Prod.mk_add_mk, add_zero] using h1
  have h1 := isTameFamily_familyCorrection (P := P) (s := s) hΞ hS hΞS hr hc u u'
  have h2 := isTameFamily_of_isSmallForm (he := P.isLocalFrameOn s) hu hu0
    (fun n => hη0 (ψ n)) (fun n => (hψ1 n).2) (hη.comp hψ) hζ
  have h3 := isTameFamily_of_isSmallForm (he := P.isLocalFrameOn s) hu hu0
    (fun n => hη0 (ψ n)) (fun n => (hψ1 n).2) (hη.comp hψ) fun n => (hζ n).shift (c (ψ n))
  have hqt := key (hp.isTameFamily.comp hψ) (hp'.isTameFamily.comp hψ) h1.1 h2
  have hsm {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
      IsSmoothFunctionFamily fun r => w (f r).1 (f r).2 := by
    subst hw
    exact (isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hΞ).comp_left hf
  have hlim {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {τ : ℕ → ℝ}
      (hτ : ∀ᶠ n in atTop, twoPlaceForm P s Ξ S (c (ψ n)) (AffineMap.lineMap u u' (r n)) u' (τ n) =
        w (f (r n)).1 (f (r n)).2) {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :
      Tendsto (fun n => fieldNorm (P.frame s) 0 (mixedPath (p (ψ n)) (p' (ψ n)) (r n)
        (familyCorrection P s Ξ S (c (ψ n)) u u' (r n) + ζ n) (τ n) y - (w (f r₀).1 (f r₀).2, 0)))
          atTop (𝓝 0) := by
    have he := P.isLocalFrameOn s
    have h4 (r : ℝ) : IsSmoothField ((w (f r).1 (f r).2, 0) : MonopoleFloer.Field Y) :=
      ⟨(hsm hf).comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
    have h5 : Tendsto (fun n => fieldNorm (P.frame s) 0
        ((w (f (r n)).1 (f (r n)).2, 0) - (w (f r₀).1 (f r₀).2, 0))) atTop (𝓝 0) := by
      have h5 := (continuous_fieldNorm_family he (P := ℝ) (z := fun r =>
        ((w (f r).1 (f r).2, 0) : MonopoleFloer.Field Y) - (w (f r₀).1 (f r₀).2, 0))
        ⟨ContMDiff.sub (hsm hf) ((h4 r₀).1.comp contMDiff_snd),
          contMDiff_const.sub contMDiff_const⟩ 0).tendsto r₀
      simp only [sub_self, fieldNorm_zero_right] at h5
      exact h5.comp hr
    have hK := add_pos_of_nonneg_of_pos
      (Real.sqrt_nonneg (∫ x, ‖y.2 x‖ ^ 2 ∂frameVolume (P.frame s))) one_pos
    refine tendsto_order.2 ⟨fun ε hε => .of_forall fun n => hε.trans_le (Real.sqrt_nonneg _),
      fun ε hε => ?_⟩
    filter_upwards [hτ, h5.eventually_lt_const (half_pos hε), hψ.eventually (eventually_le_mixedPath
      hw hp hp' hη hη0 hΞ (hS.trans hSS) (div_pos (half_pos hε) hK))] with n h6 h7 h8
    have h9 := h8 (r n) (hr1 n) (ζ n) (hζ n) (τ n) y hy
    rw [div_mul_cancel₀ _ hK.ne', h6] at h9
    have h10 := fieldNorm_add_le he 0 (isSmoothField_sub (isSmoothField_slice
      (hqt.smooth n _ (isSmoothFamily_const hy)) (τ n)) (h4 (r n)))
      (isSmoothField_sub (h4 (r n)) (h4 r₀))
    rw [sub_add_sub_cancel] at h10
    exact h10.trans_lt ((add_lt_add_of_le_of_lt h9 h7).trans_eq (add_halves ε))
  have hq {n : ℕ} {t t' : ℝ} (h1 : p (ψ n) t = p (ψ n) t') (h2 : p' (ψ n) t = p' (ψ n) t')
      (h3 : ∀ v, Ξ v t = Ξ v t') (h4 : smoothTransition (t - c (ψ n)) =
        smoothTransition (t' - c (ψ n))) (h5 : t ∉ Icc (0 : ℝ) 1) (h6 : t' ∉ Icc (0 : ℝ) 1) :
      mixedPath (p (ψ n)) (p' (ψ n)) (r n) (familyCorrection P s Ξ S (c (ψ n)) u u' (r n) + ζ n) t =
        mixedPath (p (ψ n)) (p' (ψ n)) (r n)
          (familyCorrection P s Ξ S (c (ψ n)) u u' (r n) + ζ n) t' := by
    have h7 : ζ n t = ζ n t' := by
      rw [(hζ n).eq_zero (by simpa using h5), (hζ n).eq_zero (by simpa using h6)]
    funext x
    simp only [mixedPath, familyCorrection, twoPlaceForm, TimeLine.step, Pi.add_apply, h1, h2, h3,
      h4, h7]
  refine {
    isTameFamily := hqt
    isTameFamily_shift := key (hp.isTameFamily_shift.comp hψ) (hp'.isTameFamily_shift.comp hψ)
      h1.2 h3
    tendsto_atTop := hc
    tendsto := fun t y hy => ?_
    tendsto_shift := fun t y hy => ?_
    eq_left := fun n t ht => ?_
    eq_middle := fun n t ht ht' => ?_
    eq_right := fun n t ht => ?_
    isFlowOn := hz
    energy_le := hzE }
  · refine hlim (f := fun r => (AffineMap.lineMap u u' r, t)) ?_ ?_ hy
    · simp only [AffineMap.lineMap_apply_module']
      fun_prop
    · filter_upwards [hc.eventually_ge_atTop t] with n hn
      have h4 : smoothTransition (t - c (ψ n)) = 0 :=
        smoothTransition.zero_of_nonpos (sub_nonpos.2 hn)
      simp [twoPlaceForm, TimeLine.step, h4, hw]
  · refine hlim (f := fun r => ((TimeLine.step (AffineMap.lineMap u u' r) u').toFun t, S)) ?_ ?_ hy
    · simp only [AffineMap.lineMap_apply_module', TimeLine.step]
      fun_prop
    · filter_upwards [hc.eventually_ge_atTop (S - t)] with n hn
      have h4 (v : ℝ) : Ξ v (t + c (ψ n)) = Ξ v S := (hΞS v).2 _ (by simp at hn; linarith)
      simp [twoPlaceForm, h4, hw]
  · have h4 := (hψ1 n).1
    have h5 {t : ℝ} (ht : t ≤ -(S' + 2)) : smoothTransition (t - c (ψ n)) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    refine hq ?_ ?_ (fun v => ?_) ?_ (fun h => ?_) fun h => ?_
    · rw [hp.eq_left _ t (by linarith), hp.eq_left _ (-(S' + 2)) (by linarith)]
    · rw [hp'.eq_left _ t (by linarith), hp'.eq_left _ (-(S' + 2)) (by linarith)]
    · rw [(hΞS v).1 t (by linarith), (hΞS v).1 (-(S' + 2)) (by linarith)]
    · rw [h5 ht, h5 le_rfl]
    · linarith [h.1]
    · linarith [h.1]
  · have h5 {t : ℝ} (ht : t ≤ c (ψ n) - (S' + 2)) : smoothTransition (t - c (ψ n)) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    refine hq ?_ ?_ (fun v => ?_) ?_ (fun h => ?_) fun h => ?_
    · rw [hp.eq_middle _ t (by linarith) (by linarith),
        hp.eq_middle _ (S' + 2) (by linarith) (by linarith)]
    · rw [hp'.eq_middle _ t (by linarith) (by linarith),
        hp'.eq_middle _ (S' + 2) (by linarith) (by linarith)]
    · rw [(hΞS v).2 t (by linarith), (hΞS v).2 (S' + 2) (by linarith)]
    · rw [h5 ht', h5 (by linarith)]
    · linarith [h.2]
    · linarith [h.2]
  · have h4 := (hψ1 n).1
    have h5 {t : ℝ} (ht : c (ψ n) + (S' + 2) ≤ t) : smoothTransition (t - c (ψ n)) = 1 :=
      smoothTransition.one_of_one_le (by linarith)
    refine hq ?_ ?_ (fun v => ?_) ?_ (fun h => ?_) fun h => ?_
    · rw [hp.eq_right _ t (by linarith), hp.eq_right _ (c (ψ n) + (S' + 2)) (by linarith)]
    · rw [hp'.eq_right _ t (by linarith), hp'.eq_right _ (c (ψ n) + (S' + 2)) (by linarith)]
    · rw [(hΞS v).2 t (by linarith), (hΞS v).2 (c (ψ n) + (S' + 2)) (by linarith)]
    · rw [h5 ht, h5 le_rfl]
    · linarith [h.2]
    · linarith [h.2]

end Mixtures

end DataPath

end FurtherProofs.MonopoleKnot
