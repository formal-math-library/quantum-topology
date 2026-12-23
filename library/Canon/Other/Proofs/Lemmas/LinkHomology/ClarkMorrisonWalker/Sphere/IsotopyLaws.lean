import Canon.Other.Proofs.Lemmas.Analysis.ClosedCurveParameter
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.IsotopyComposition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies in the sphere up to isotopy form a groupoid

The laws are proved for isotopy among isotopies whose stages stay in a given set, so that they
hold both in the sphere and off the pole.

## Main definitions

* `SphereIsotopy.StaysIn`, `SphereIsotopy.IsIsotopicIn`;
* `SphereIsotopy.retime`: a change of time;
* `SphereIsotopy.reverse`: an isotopy run backwards.

## Main results

* `SphereIsotopy.IsIsotopicIn.congr_left`, `SphereIsotopy.IsIsotopicIn.congr_right`;
* `SphereIsotopy.isIsotopicIn_trans_assoc`, `SphereIsotopy.isIsotopicIn_refl_trans`,
  `SphereIsotopy.isIsotopicIn_trans_refl`, `SphereIsotopy.isIsotopicIn_trans_reverse`.
-/

noncomputable section

open scoped ContDiff
open Function Set
open Real (smoothTransition)

namespace Canon.SphereIsotopy

variable {L₀ L₁ L₂ L₃ : SphereLink} {U : Set (EuclideanSpace ℝ (Fin 4))}

/-- All stages of the isotopy lie in `U`. -/
def StaysIn (f : SphereIsotopy L₀ L₁) (U : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∀ i s t, f.curve i s t ∈ U

/-- The isotopies are joined by a smooth family of isotopies whose stages lie in `U`. -/
def IsIsotopicIn (U : Set (EuclideanSpace ℝ (Fin 4))) (f g : SphereIsotopy L₀ L₁) : Prop :=
  ∃ family : ℝ → SphereIsotopy L₀ L₁,
    family 0 = f ∧ family 1 = g ∧ (∀ u, (family u).component = f.component) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (family p.1).curve i p.2.1 p.2.2) ∧
      ∀ u, (family u).StaysIn U

theorem isIsotopic_iff {f g : SphereIsotopy L₀ L₁} :
    f.IsIsotopic g ↔ f.IsIsotopicIn univ g :=
  ⟨fun ⟨F, h0, h1, hc, hs⟩ => ⟨F, h0, h1, hc, hs, fun _ _ _ _ => mem_univ _⟩,
    fun ⟨F, h0, h1, hc, hs, _⟩ => ⟨F, h0, h1, hc, hs⟩⟩

theorem IsIsotopicIn.staysIn_left {f g : SphereIsotopy L₀ L₁} (h : f.IsIsotopicIn U g) :
    f.StaysIn U := by
  obtain ⟨F, h0, -, -, -, hU⟩ := h
  exact h0 ▸ hU 0

theorem IsIsotopicIn.staysIn_right {f g : SphereIsotopy L₀ L₁} (h : f.IsIsotopicIn U g) :
    g.StaysIn U := by
  obtain ⟨F, -, h1, -, -, hU⟩ := h
  exact h1 ▸ hU 1

theorem component_eq_of_curve_eq {f g : SphereIsotopy L₀ L₁} (h : f.curve = g.curve) :
    g.component = f.component :=
  Equiv.ext fun i => (L₁.eq_imp _ _ ((g.reparam i).toFun 0) ((f.reparam i).toFun 0)
    ((g.final_eq i 1 0 le_rfl).symm.trans ((congrFun (congrFun (congrFun h.symm i) 1) 0).trans
      (f.final_eq i 1 0 le_rfl)))).1

theorem IsIsotopicIn.of_curve_eq {f g : SphereIsotopy L₀ L₁} (h : f.curve = g.curve)
    (hf : f.StaysIn U) : f.IsIsotopicIn U g := by
  classical
  refine ⟨fun u => if u ≤ 0 then f else g, if_pos le_rfl, if_neg one_pos.not_ge, fun u => ?_,
    fun i => ?_, fun u => ?_⟩
  · dsimp only
    split_ifs
    exacts [rfl, component_eq_of_curve_eq h]
  · refine Eq.subst (motive := fun F => ContDiff ℝ ∞ F) ?_ ((f.smooth i).comp contDiff_snd)
    funext p
    dsimp only [Function.comp_apply, Function.uncurry]
    split_ifs
    exacts [rfl, by rw [h]]
  · dsimp only
    split_ifs
    exacts [hf, fun i s t => h ▸ hf i s t]

protected theorem IsIsotopicIn.refl {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    f.IsIsotopicIn U f :=
  .of_curve_eq rfl hf

theorem IsIsotopicIn.symm {f g : SphereIsotopy L₀ L₁} (h : f.IsIsotopicIn U g) :
    g.IsIsotopicIn U f := by
  obtain ⟨F, h0, h1, hc, hs, hU⟩ := h
  exact ⟨fun u => F (1 - u), by simp [h1], by simp [h0], fun u => by rw [hc, ← h1, hc],
    fun i => (hs i).comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd),
    fun u => hU (1 - u)⟩

theorem IsIsotopicIn.trans {f g h : SphereIsotopy L₀ L₁} (hfg : f.IsIsotopicIn U g)
    (hgh : g.IsIsotopicIn U h) : f.IsIsotopicIn U h := by
  obtain ⟨F, hF0, hF1, hFc, hFs, hFU⟩ := hfg
  obtain ⟨G, hG0, hG1, hGc, hGs, hGU⟩ := hgh
  refine ⟨fun u => if u ≤ 1 / 2 then F (smoothTransition (2 * u))
    else G (smoothTransition (2 * u - 1)), ?_, ?_, fun u => ?_, fun i => ?_, fun u => ?_⟩
  · simp [hF0]
  · dsimp only
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothTransition.one, hG1]
  · dsimp only
    split
    exacts [hFc _, by rw [hGc, ← hF1, hFc]]
  · have h' : (fun p : ℝ × ℝ × ℝ => (if p.1 ≤ 1 / 2 then F (smoothTransition (2 * p.1))
        else G (smoothTransition (2 * p.1 - 1))).curve i p.2.1 p.2.2) = fun p =>
          (F (smoothTransition (2 * p.1))).curve i p.2.1 p.2.2 +
            (G (smoothTransition (2 * p.1 - 1))).curve i p.2.1 p.2.2 -
          g.curve i p.2.1 p.2.2 := by
      funext p
      split_ifs with hp
      · rw [smoothTransition.zero_of_nonpos (x := 2 * p.1 - 1) (by linarith), hG0,
          add_sub_cancel_right]
      · rw [smoothTransition.one_of_one_le (x := 2 * p.1) (by linarith), hF1,
          add_sub_cancel_left]
    rw [h']
    refine ContDiff.sub (ContDiff.add ?_ ?_) ((g.smooth i).comp contDiff_snd)
    · exact (hFs i).comp ((smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    · exact (hGs i).comp ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)
  · dsimp only
    split
    exacts [hFU _, hGU _]

/-- The isotopy run at the times `ψ`. -/
def retime (f : SphereIsotopy L₀ L₁) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ s, s ≤ 0 → ψ s ≤ 0) (h₁ : ∀ s, 1 ≤ s → 1 ≤ ψ s) : SphereIsotopy L₀ L₁ where
  curve i s := f.curve i (ψ s)
  norm_curve i s := f.norm_curve i (ψ s)
  smooth i := (f.smooth i).comp ((hψ.comp contDiff_fst).prodMk contDiff_snd)
  periodic i s := f.periodic i (ψ s)
  deriv_ne_zero i s := f.deriv_ne_zero i (ψ s)
  eq_imp i j s := f.eq_imp i j (ψ s)
  start_eq i s hs := f.start_eq i _ (h₀ s hs)
  component := f.component
  reparam := f.reparam
  final_eq i s t hs := f.final_eq i _ t (h₁ s hs)

theorem StaysIn.trans {f : SphereIsotopy L₀ L₁} {g : SphereIsotopy L₁ L₂} (hf : f.StaysIn U)
    (hg : g.StaysIn U) : (f.trans g).StaysIn U := fun i s t => by
  show (if s ≤ 1 / 2 then _ else _) ∈ U
  split
  exacts [hf _ _ _, hg _ _ _]

theorem StaysIn.retime {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h₀ : ∀ s, s ≤ 0 → ψ s ≤ 0) (h₁ : ∀ s, 1 ≤ s → 1 ≤ ψ s) :
    (f.retime ψ hψ h₀ h₁).StaysIn U :=
  fun i s t => hf i (ψ s) t

theorem IsIsotopicIn.congr_left {f : SphereIsotopy L₀ L₁} {g g' : SphereIsotopy L₁ L₂}
    (hf : f.StaysIn U) (h : g.IsIsotopicIn U g') : (f.trans g).IsIsotopicIn U (f.trans g') := by
  obtain ⟨G, h0, h1, hc, hs, hU⟩ := h
  refine ⟨fun u => f.trans (G u), congrArg f.trans h0, congrArg f.trans h1, fun u => ?_,
    fun i => ?_,
    fun u => hf.trans (hU u)⟩
  · exact congrArg f.component.trans (hc u)
  have e : (fun p : ℝ × ℝ × ℝ => (f.trans (G p.1)).curve i p.2.1 p.2.2) = fun p =>
      f.curve i (2 * p.2.1) p.2.2 +
        (G p.1).curve (f.component i) (2 * p.2.1 - 1) ((f.reparam i).toFun p.2.2) -
      L₁.curve (f.component i) ((f.reparam i).toFun p.2.2) := by
    funext ⟨u, s, t⟩
    simp only [SphereIsotopy.trans]
    split_ifs with hs'
    · rw [congrFun ((G u).start_eq (f.component i) (2 * s - 1) (by linarith)),
        add_sub_cancel_right]
    · rw [f.final_eq i (2 * s) t (by linarith), add_sub_cancel_left]
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (f.reparam i).toFun p.2.2 :=
    (f.reparam i).smooth.comp (contDiff_snd.comp contDiff_snd)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * p.2.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  rw [e]
  exact (((f.smooth i).comp (hσ.prodMk (contDiff_snd.comp contDiff_snd))).add
    ((hs _).comp (contDiff_fst.prodMk ((hσ.sub contDiff_const).prodMk ht)))).sub
      ((L₁.smooth _).comp ht)

theorem IsIsotopicIn.congr_right {f f' : SphereIsotopy L₀ L₁} {g : SphereIsotopy L₁ L₂}
    (hg : g.StaysIn U) (h : f.IsIsotopicIn U f') : (f.trans g).IsIsotopicIn U (f'.trans g) := by
  obtain ⟨F, h0, h1, hc, hs, hU⟩ := h
  refine ⟨fun u => (F u).trans g, congrArg (·.trans g) h0, congrArg (·.trans g) h1, fun u => ?_,
    fun i => ?_,
    fun u => (hU u).trans hg⟩
  · exact congrArg (fun e => e.trans g.component) (hc u)
  set j := f.component i with hj
  have hend : ∀ u t, (F u).curve i 1 t = L₁.curve j (((F u).reparam i).toFun t) := fun u t => by
    rw [hj, ← hc u, (F u).final_eq i 1 t le_rfl]
  have e : (fun p : ℝ × ℝ × ℝ => ((F p.1).trans g).curve i p.2.1 p.2.2) = fun p =>
      (F p.1).curve i (2 * p.2.1) p.2.2 +
        g.curve j (2 * p.2.1 - 1) (((F p.1).reparam i).toFun p.2.2) -
      (F p.1).curve i 1 p.2.2 := by
    funext ⟨u, s, t⟩
    simp only [SphereIsotopy.trans, hc u]
    split_ifs with hs'
    · rw [congrFun (g.start_eq j (2 * s - 1) (by linarith)), hend, add_sub_cancel_right]
    · rw [(F u).final_eq i (2 * s) t (by linarith), (F u).final_eq i 1 t le_rfl,
        add_sub_cancel_left]
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * p.2.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hone : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (F p.1).curve i 1 p.2.2 :=
    (hs i).comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
  rw [e]
  refine (((hs i).comp (contDiff_fst.prodMk (hσ.prodMk
    (contDiff_snd.comp contDiff_snd)))).add ?_).sub hone
  exact contDiff_comp_curve_parameter (L₁.smooth j) (L₁.periodic j) (L₁.deriv_ne_zero j)
    (fun s t h => (L₁.eq_imp j j s t h).2)
    ((funext fun p => hend p.1 p.2.2 : (fun p : ℝ × ℝ × ℝ => (F p.1).curve i 1 p.2.2) = _) ▸ hone)
    (hσ.sub contDiff_const) (g.smooth j) (g.periodic j)

/-- Retimings of one isotopy are isotopic. -/
theorem isIsotopicIn_retime {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) {ψ ψ' : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h₀ : ∀ s, s ≤ 0 → ψ s ≤ 0) (h₁ : ∀ s, 1 ≤ s → 1 ≤ ψ s)
    (hψ' : ContDiff ℝ ∞ ψ') (h₀' : ∀ s, s ≤ 0 → ψ' s ≤ 0) (h₁' : ∀ s, 1 ≤ s → 1 ≤ ψ' s) :
    (f.retime ψ hψ h₀ h₁).IsIsotopicIn U (f.retime ψ' hψ' h₀' h₁') := by
  have hw : ∀ u : ℝ, 0 ≤ smoothTransition u ∧ 0 ≤ 1 - smoothTransition u := fun u =>
    ⟨smoothTransition.nonneg u, sub_nonneg.2 (smoothTransition.le_one u)⟩
  refine ⟨fun u => f.retime (fun s => (1 - smoothTransition u) * ψ s + smoothTransition u * ψ' s)
      ((contDiff_const.mul hψ).add (contDiff_const.mul hψ'))
      (fun s hs => by nlinarith [h₀ s hs, h₀' s hs, hw u])
      (fun s hs => by nlinarith [h₁ s hs, h₁' s hs, hw u]), ?_, ?_, fun _ => rfl, fun i => ?_,
    fun u => hf.retime _ _ _⟩
  · simp
  · simp
  · exact (f.smooth i).comp
      ((((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        (hψ.comp (contDiff_fst.comp contDiff_snd))).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul
          (hψ'.comp (contDiff_fst.comp contDiff_snd)))).prodMk (contDiff_snd.comp contDiff_snd))

/-- An isotopy is isotopic to each of its retimings. -/
theorem isIsotopicIn_retime_self {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h₀ : ∀ s, s ≤ 0 → ψ s ≤ 0) (h₁ : ∀ s, 1 ≤ s → 1 ≤ ψ s) :
    f.IsIsotopicIn U (f.retime ψ hψ h₀ h₁) :=
  (IsIsotopicIn.of_curve_eq (g := f.retime id contDiff_id (fun _ h => h) fun _ h => h) rfl hf).trans
    (isIsotopicIn_retime hf _ _ _ _ _ _)

theorem isIsotopicIn_refl_trans {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    ((SphereIsotopy.refl L₀).trans f).IsIsotopicIn U f := by
  refine ((isIsotopicIn_retime_self hf (ψ := fun s => 2 * s - 1)
    ((contDiff_const.mul contDiff_id).sub contDiff_const) (fun s hs => by linarith)
    (fun s hs => by linarith)).trans (.of_curve_eq ?_ (hf.retime _ _ _))).symm
  funext i s t
  simp only [retime, SphereIsotopy.trans, SphereIsotopy.refl]
  split_ifs with hs
  · exact congrFun (f.start_eq i _ (by linarith)) t
  · rfl

theorem isIsotopicIn_trans_refl {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    (f.trans (SphereIsotopy.refl L₁)).IsIsotopicIn U f := by
  refine ((isIsotopicIn_retime_self hf (ψ := fun s => 2 * s) (contDiff_const.mul contDiff_id)
    (fun s hs => by linarith) (fun s hs => by linarith)).trans
      (.of_curve_eq ?_ (hf.retime _ _ _))).symm
  funext i s t
  simp only [retime, SphereIsotopy.trans, SphereIsotopy.refl]
  split_ifs with hs
  · rfl
  · exact f.final_eq i _ t (by linarith)

/-- The step between the times `1/3` and `2/3`, at rest near `0` and `1`. -/
def middleStep (s : ℝ) : ℝ := smoothTransition (3 * s - 1)

theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem middleStep_of_le {s : ℝ} (hs : s ≤ 1 / 3) : middleStep s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem middleStep_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : middleStep s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The isotopy run in the middle third of the time. -/
def middle (f : SphereIsotopy L₀ L₁) : SphereIsotopy L₀ L₁ :=
  f.retime middleStep contDiff_middleStep
    (fun _ hs => (middleStep_of_le (by linarith)).le)
    fun _ hs => (middleStep_of_ge (by linarith)).ge

theorem isIsotopicIn_middle {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    f.IsIsotopicIn U f.middle :=
  isIsotopicIn_retime_self hf _ _ _

theorem isIsotopicIn_trans_assoc {f : SphereIsotopy L₀ L₁} {g : SphereIsotopy L₁ L₂}
    {h : SphereIsotopy L₂ L₃} (hf : f.StaysIn U) (hg : g.StaysIn U) (hh : h.StaysIn U) :
    ((f.trans g).trans h).IsIsotopicIn U (f.trans (g.trans h)) := by
  let ψ : ℝ → ℝ := fun s => middleStep (4 * s) / 2 + middleStep (4 * s - 1) / 4 +
    middleStep (2 * s - 1) / 4
  have hψ : ContDiff ℝ ∞ ψ :=
    (((contDiff_middleStep.comp (contDiff_const.mul contDiff_id)).div_const 2).add
      ((contDiff_middleStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const
        4)).add ((contDiff_middleStep.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const 4)
  have h₀ : ∀ s, s ≤ 0 → ψ s ≤ 0 := fun s hs => le_of_eq (by
    simp only [ψ]
    rw [middleStep_of_le (by linarith), middleStep_of_le (by linarith),
      middleStep_of_le (by linarith)]
    norm_num)
  have h₁ : ∀ s, 1 ≤ s → 1 ≤ ψ s := fun s hs => ge_of_eq (by
    simp only [ψ]
    rw [middleStep_of_ge (by linarith), middleStep_of_ge (by linarith),
      middleStep_of_ge (by linarith)]
    norm_num)
  have hX : (f.trans (g.trans h)).StaysIn U := hf.trans (hg.trans hh)
  have hf' := isIsotopicIn_middle hf
  have hg' := isIsotopicIn_middle hg
  have hh' := isIsotopicIn_middle hh
  refine ((((hf'.congr_right hg).trans (hg'.congr_left hf'.staysIn_right)).congr_right hh).trans
    (hh'.congr_left (hf'.staysIn_right.trans hg'.staysIn_right))).trans ?_
  refine ((isIsotopicIn_retime_self hX hψ h₀ h₁).trans
    (.of_curve_eq ?_ (hX.retime _ _ _))).symm
  funext i s t
  have h01 : ∀ x, 0 ≤ middleStep x ∧ middleStep x ≤ 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  simp only [retime, middle, SphereIsotopy.trans]
  by_cases hs : s ≤ 1 / 2
  · have hc : middleStep (2 * s - 1) = 0 := middleStep_of_le (by linarith)
    by_cases hs' : 2 * s ≤ 1 / 2
    · have hb : middleStep (4 * s - 1) = 0 := middleStep_of_le (by linarith)
      have : ψ s ≤ 1 / 2 := by simp only [ψ, hb, hc]; linarith [(h01 (4 * s)).2]
      rw [if_pos this, if_pos hs, if_pos hs']
      simp only [ψ, hb, hc]
      ring_nf
    · have ha : middleStep (4 * s) = 1 := middleStep_of_ge (by linarith)
      rw [if_pos hs, if_neg hs']
      by_cases hb0 : middleStep (4 * s - 1) = 0
      · rw [if_pos (by simp [ψ, ha, hb0, hc]),
          f.final_eq i _ t (by simp [ψ, ha, hb0, hc]),
          show 2 * (2 * s) - 1 = 4 * s - 1 by ring, hb0,
          congrFun (g.start_eq _ 0 le_rfl)]
      have hb : 0 < middleStep (4 * s - 1) := (h01 _).1.lt_of_ne' hb0
      rw [if_neg (by simp only [ψ, ha, hc]; linarith),
        if_pos (by simp only [ψ, ha, hc]; linarith [(h01 (4 * s - 1)).2])]
      simp only [ψ, ha, hc]
      ring_nf
  · have ha : middleStep (4 * s) = 1 := middleStep_of_ge (by linarith)
    have hb : middleStep (4 * s - 1) = 1 := middleStep_of_ge (by linarith)
    rw [if_neg (show ¬ψ s ≤ 1 / 2 by
        simp only [ψ, ha, hb]; linarith [(h01 (2 * s - 1)).1]), if_neg hs]
    by_cases hc : middleStep (2 * s - 1) = 0
    · rw [if_pos (by simp [ψ, ha, hb, hc]; norm_num), g.final_eq _ _ _
        (by simp [ψ, ha, hb, hc]; norm_num), hc, congrFun (h.start_eq _ 0 le_rfl)]
      rfl
    · have hc' : 0 < middleStep (2 * s - 1) := (h01 _).1.lt_of_ne' hc
      rw [if_neg (by simp only [ψ, ha, hb]; linarith)]
      simp only [ψ, ha, hb]
      ring_nf
      rfl

/-- The isotopy run backwards. -/
def reverse (f : SphereIsotopy L₀ L₁) : SphereIsotopy L₁ L₀ where
  curve j s t :=
    f.curve (f.component.symm j) (1 - s) ((f.reparam (f.component.symm j)).symm.toFun t)
  norm_curve j s t := f.norm_curve _ _ _
  smooth j := (f.smooth _).comp ((contDiff_const.sub contDiff_fst).prodMk
    ((f.reparam _).symm.smooth.comp contDiff_snd))
  periodic j s t := by
    simp only [CircleReparam.map_add_one]
    exact f.periodic _ _ _
  deriv_ne_zero j s t := by
    have hd : Differentiable ℝ (f.curve (f.component.symm j) (1 - s)) :=
      ((f.smooth _).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [show (fun t => f.curve (f.component.symm j) (1 - s)
        ((f.reparam (f.component.symm j)).symm.toFun t)) =
        f.curve (f.component.symm j) (1 - s) ∘ (f.reparam (f.component.symm j)).symm.toFun from rfl,
      deriv.scomp t (hd _) (CircleReparam.differentiable _ t)]
    exact smul_ne_zero (CircleReparam.deriv_pos _ t).ne' (f.deriv_ne_zero _ _ _)
  eq_imp j j' s t t' h := by
    obtain ⟨he, k, hk⟩ := f.eq_imp _ _ _ _ _ h
    obtain rfl := f.component.symm.injective he
    refine ⟨rfl, k, ?_⟩
    have h' := congrArg (f.reparam (f.component.symm j)).toFun hk
    simp only [CircleReparam.symm, CircleReparam.map_add_int, CircleReparam.toFun_symm] at h'
    exact h'
  start_eq j s hs := funext fun t => by
    rw [f.final_eq _ _ _ (by linarith), Equiv.apply_symm_apply]
    simp [CircleReparam.symm, CircleReparam.toFun_symm]
  component := f.component.symm
  reparam j := (f.reparam (f.component.symm j)).symm
  final_eq j s t hs := by rw [f.start_eq _ _ (by linarith)]

theorem StaysIn.reverse {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) : f.reverse.StaysIn U :=
  fun _ _ _ => hf _ _ _

theorem reverse_reverse_curve (f : SphereIsotopy L₀ L₁) : f.reverse.reverse.curve = f.curve := by
  funext i s t
  simp only [SphereIsotopy.reverse, Equiv.symm_symm, Equiv.symm_apply_apply, sub_sub_cancel]
  congr 1
  refine (f.reparam i).strictMono.injective ?_
  simp [CircleReparam.symm, CircleReparam.toFun_symm]

/-- An isotopy followed by its reversal is isotopic to the isotopy at rest. -/
theorem isIsotopicIn_trans_reverse {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    (f.trans f.reverse).IsIsotopicIn U (SphereIsotopy.refl L₀) := by
  have hf' := isIsotopicIn_middle hf
  -- the isotopy run forth and back as far as `φ`
  let φ : ℝ → ℝ := fun s => middleStep (2 * s) - middleStep (2 * s - 1)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_middleStep.comp (contDiff_const.mul contDiff_id)).sub
    (contDiff_middleStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have h0 : ∀ s, s ≤ 0 ∨ 1 ≤ s → φ s = 0 := fun s hs => by
    rcases hs with hs | hs
    · simp [φ, middleStep_of_le (show 2 * s ≤ 1 / 3 by linarith),
        middleStep_of_le (show 2 * s - 1 ≤ 1 / 3 by linarith)]
    · simp [φ, middleStep_of_ge (show 2 / 3 ≤ 2 * s by linarith),
        middleStep_of_ge (show 2 / 3 ≤ 2 * s - 1 by linarith)]
  let fold : ℝ → SphereIsotopy L₀ L₀ := fun u =>
    { curve := fun i s => f.curve i ((1 - smoothTransition u) * φ s)
      norm_curve := fun i s => f.norm_curve i _
      smooth := fun i => (f.smooth i).comp
        (((contDiff_const (c := 1 - smoothTransition u)).mul (hφ.comp contDiff_fst)).prodMk
          contDiff_snd)
      periodic := fun i s => f.periodic i _
      deriv_ne_zero := fun i s => f.deriv_ne_zero i _
      eq_imp := fun i j s => f.eq_imp i j _
      start_eq := fun i s hs => by rw [h0 s (.inl hs), mul_zero, f.start_eq i 0 le_rfl]
      component := Equiv.refl _
      reparam := fun _ => .id
      final_eq := fun i s t hs => by
        rw [h0 s (.inr hs), mul_zero, f.start_eq i 0 le_rfl]
        rfl }
  refine ((hf'.congr_right hf.reverse).trans
    ((isIsotopicIn_middle hf.reverse).congr_left hf'.staysIn_right)).trans ?_
  have hfold : (fold 0).IsIsotopicIn U (fold 1) :=
    ⟨fold, rfl, rfl, fun _ => rfl, fun i => (f.smooth i).comp
      (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        (hφ.comp (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)),
      fun u i s t => hf i _ t⟩
  refine (IsIsotopicIn.of_curve_eq ?_ (hf'.staysIn_right.trans
    (isIsotopicIn_middle hf.reverse).staysIn_right)).trans
      (hfold.trans (.of_curve_eq ?_ hfold.staysIn_right))
  · funext i s t
    simp only [fold, φ, middle, retime, SphereIsotopy.trans, SphereIsotopy.reverse,
      smoothTransition.zero, sub_zero, one_mul, Equiv.symm_apply_apply]
    split_ifs with hs
    · rw [middleStep_of_le (show 2 * s - 1 ≤ 1 / 3 by linarith), sub_zero]
    · rw [middleStep_of_ge (show 2 / 3 ≤ 2 * s by linarith)]
      congr 1
      refine (f.reparam i).strictMono.injective ?_
      simp [CircleReparam.symm, CircleReparam.toFun_symm]
  · funext i s t
    simp only [fold, SphereIsotopy.refl, smoothTransition.one, sub_self, zero_mul]
    exact congrFun (f.start_eq i 0 le_rfl) t

/-- The reversal of an isotopy followed by the isotopy is isotopic to the isotopy at rest. -/
theorem isIsotopicIn_reverse_trans {f : SphereIsotopy L₀ L₁} (hf : f.StaysIn U) :
    (f.reverse.trans f).IsIsotopicIn U (SphereIsotopy.refl L₁) :=
  ((IsIsotopicIn.of_curve_eq f.reverse_reverse_curve.symm hf).congr_left hf.reverse).trans
    (isIsotopicIn_trans_reverse hf.reverse)

end Canon.SphereIsotopy

end
