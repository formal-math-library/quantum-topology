/-
Paths of perturbations which are finite sums with weights.
-/
import Canon.Lemmas.MonopoleFloer.Lines.StillFamilies

/-!
# Weighted paths of perturbations

A path of perturbations of a slice leads from the perturbation of one datum to that of another one.
It is a finite sum with weights, up to one-forms.  During some time only one-forms act.  Such paths
may be joined one after the other, and any two of them with the same ends are homotopic.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsWeightedPath X X' R p`: the path `p` from `X` to `X'`.
* `FurtherProofs.MonopoleKnot.DataPath.joinPath p p' T c`: one path after the other.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsWeightedPath.join`: joined paths.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.exists_isEquationOf_lineMap`: **the homotopies**.
-/

open scoped ContDiff
open Manifold MonopoleFloer Real Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The perturbations `p t` are those of the datum `X` before the time `-R`, and those of `X'` after
the time `R`.  They are a finite sum with weights, and a one-form.  From the time `0` to the time
`1` only the one-form acts. -/
structure IsWeightedPath (X X' : (P.datum s).LabelledDatum lab a) (R : ℝ)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop where
  one_le : 1 ≤ R
  eq_left (t : ℝ) : t < -R → p t = X.perturbation
  eq_right (t : ℝ) : R < t → p t = X'.perturbation
  exists_eq_sum : ∃ (J : Type) (_ : Fintype J)
    (q : J → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (β : J → ℝ → ℝ)
    (w : ℝ → Y → Fin 3 → ℝ),
    (∀ j, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (q j)) ∧ (∀ j, ContDiff ℝ ∞ (β j)) ∧
    (∀ j, ∀ t ∈ Icc 0 1, β j t = 0) ∧ IsSmoothFunctionFamily w ∧
    ∀ t x, p t x = ∑ j, β j t • q j x + (w t, 0)

/-- The path `p` up to the time `T`, and then the path `p'`, later by the time `c`. -/
def joinPath (p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (T c t : ℝ) :
    MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
  if t ≤ T then p t else p' (t - c)

variable {X X' X'' : (P.datum s).LabelledDatum lab a} {R R' : ℝ}
  {p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

theorem IsWeightedPath.mono (h : IsWeightedPath X X' R p) (hR : R ≤ R') :
    IsWeightedPath X X' R' p where
  one_le := h.one_le.trans hR
  eq_left t ht := h.eq_left t (ht.trans_le (neg_le_neg hR))
  eq_right t ht := h.eq_right t (hR.trans_lt ht)
  exists_eq_sum := h.exists_eq_sum

/-- **Joined paths** of perturbations. -/
theorem IsWeightedPath.join (h : IsWeightedPath X X' R p) (h' : IsWeightedPath X' X'' R' p')
    {T c : ℝ} (hT : R < T) (hc : T + R' < c) :
    IsWeightedPath X X'' (c + R') (joinPath p p' T c) := by
  have h0 := h.one_le
  have h0' := h'.one_le
  obtain ⟨J, _, q, β, w, hq, hβ, hβ0, hw, hp⟩ := h.exists_eq_sum
  obtain ⟨J', _, q', β', w', hq', hβ', hβ0', hw', hp'⟩ := h'.exists_eq_sum
  let ψ (t : ℝ) : ℝ := smoothTransition ((t - R) / (c - R' - R))
  have hψ : ContDiff ℝ ∞ ψ := smoothTransition.contDiff.comp (by fun_prop)
  have h1 : 0 < c - R' - R := by linarith
  have hψ0 {t : ℝ} (ht : t ≤ R) : ψ t = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  have hψ1 {t : ℝ} (ht : c - R' ≤ t) : ψ t = 1 :=
    smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith))
  have h2 (t : ℝ) (x : MonopoleFloer.Field Y) :
      joinPath p p' T c t x = (1 - ψ t) • p t x + ψ t • p' (t - c) x := by
    unfold joinPath
    rcases le_or_gt t R with ht | ht
    · rw [if_pos (ht.trans hT.le), hψ0 ht, sub_zero, one_smul, zero_smul, add_zero]
    rcases le_or_gt (c - R') t with ht' | ht'
    · rw [if_neg (by linarith), hψ1 ht', sub_self, one_smul, zero_smul, zero_add]
    · rw [h.eq_right t ht, h'.eq_left (t - c) (by linarith)]
      exact (congrFun (ite_self _) x).trans (Convex.combo_self (sub_add_cancel 1 (ψ t))
        (X'.perturbation x : MonopoleFloer.Field Y)).symm
  refine ⟨by linarith, fun t ht => ?_, fun t ht => ?_, J ⊕ J', inferInstance, Sum.elim q q',
    Sum.elim (fun j t => (1 - ψ t) * β j t) fun j t => ψ t * β' j (t - c),
    fun t => (1 - ψ t) • w t + ψ t • w' (t - c), Sum.rec hq hq', ?_, ?_, ?_, fun t x => ?_⟩
  · exact (if_pos (by linarith)).trans (h.eq_left t (by linarith))
  · exact (if_neg (by linarith)).trans (h'.eq_right _ (by linarith))
  · rintro (j | j)
    exacts [(contDiff_const.sub hψ).mul (hβ j),
      hψ.mul ((hβ' j).comp (contDiff_id.sub contDiff_const))]
  · rintro (j | j) t ht
    exacts [(congrArg _ (hβ0 j t ht)).trans (mul_zero _),
      (congrArg (· * _) (hψ0 (ht.2.trans h0))).trans (zero_mul _)]
  · have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × Y => ψ x.1 :=
      hψ.contMDiff.comp contMDiff_fst
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun x : ℝ × Y => (x.1 - c, x.2) :=
      ((contDiff_id.sub contDiff_const).comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
    exact ((contMDiff_const.sub h3).smul hw).add (h3.smul (ContMDiff.comp hw' h4))
  · rw [h2, hp, hp', Fintype.sum_sum_type, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
      add_add_add_comm]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_smul]
    refine congrArg _ (Prod.ext rfl ?_)
    simp

/-- One more one-form, which acts for some time only. -/
theorem IsWeightedPath.add_form (h : IsWeightedPath X X' R p) {w : ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily w) (hw0 : ∀ t, R < |t| → w t = 0) :
    IsWeightedPath X X' R fun t x => p t x + (w t, 0) where
  one_le := h.one_le
  eq_left t ht := by
    rw [h.eq_left t ht, hw0 t (lt_abs.2 (.inr (lt_neg.1 ht)))]
    exact funext fun _ => add_zero _
  eq_right t ht := by
    rw [h.eq_right t ht, hw0 t (lt_abs.2 (.inl ht))]
    exact funext fun _ => add_zero _
  exists_eq_sum := by
    obtain ⟨J, _, q, β, v, hq, hβ, hβ0, hv, hp⟩ := h.exists_eq_sum
    refine ⟨J, inferInstance, q, β, fun t => v t + w t, hq, hβ, hβ0, ContMDiff.add hv hw,
      fun t x => ?_⟩
    rw [hp, add_assoc]
    exact congrArg _ (Prod.ext rfl (add_zero 0))

/-- Weighted paths with the perturbations of both data apart.  The other terms act for some time
only. -/
private theorem IsWeightedPath.exists_eq (h : IsWeightedPath X X' R p)
    {q₀ q₁ : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (h₀ : ∀ t < -R, p t = q₀)
    (h₁ : ∀ t > R, p t = q₁) : ∃ (J : Type) (_ : Fintype J)
      (q : J → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (β : J → ℝ → ℝ)
      (w : ℝ → Y → Fin 3 → ℝ),
      (∀ j, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (q j)) ∧
      (∀ j, ContDiff ℝ ∞ (β j)) ∧ (∀ j, ∀ t, t ∈ Icc 0 1 ∨ R + 1 < |t| → β j t = 0) ∧
      IsSmoothFunctionFamily w ∧ (∀ t, R + 1 < |t| → w t = 0) ∧
      ∀ t x, p t x = smoothTransition (-t - R) • q₀ x + smoothTransition (t - R) • q₁ x +
        ∑ j, β j t • q j x + (w t, 0) := by
  have h0 := h.one_le
  obtain ⟨J, _, q, β, w, hq, hβ, hβ0, hw, hp⟩ := h.exists_eq_sum
  let χ (t : ℝ) : ℝ := 1 - smoothTransition (-t - R) - smoothTransition (t - R)
  have hχ : ContDiff ℝ ∞ χ := (contDiff_const.sub (smoothTransition.contDiff.comp
    (by fun_prop))).sub (smoothTransition.contDiff.comp (by fun_prop))
  have hχ0 {t : ℝ} (ht : R + 1 < |t|) : χ t = 0 := by
    rcases lt_abs.1 ht with ht | ht
    · have h1 := smoothTransition.zero_of_nonpos (x := -t - R) (by linarith)
      have h2 := smoothTransition.one_of_one_le (x := t - R) (by linarith)
      simp only [χ, h1, h2, sub_zero, sub_self]
    · have h1 := smoothTransition.one_of_one_le (x := -t - R) (by linarith)
      have h2 := smoothTransition.zero_of_nonpos (x := t - R) (by linarith)
      simp only [χ, h1, h2, sub_self]
  refine ⟨J, inferInstance, q, fun j t => χ t * β j t, fun t => χ t • w t, hq,
    fun j => hχ.mul (hβ j), fun j t ht => ?_, ?_, fun t ht => ?_, fun t x => ?_⟩
  · rcases ht with ht | ht
    · exact (congrArg _ (hβ0 j t ht)).trans (mul_zero _)
    · exact (congrArg (· * _) (hχ0 ht)).trans (zero_mul _)
  · exact ContMDiff.smul (hχ.contMDiff.comp contMDiff_fst) hw
  · exact (congrArg (· • w t) (hχ0 ht)).trans (zero_smul _ _)
  · have h1 (b : ℝ) (q₀ : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (hb : 0 < b → p t = q₀) :
        smoothTransition b • q₀ x = smoothTransition b • p t x := by
      rcases le_or_gt b 0 with hb' | hb'
      · rw [smoothTransition.zero_of_nonpos hb', zero_smul, zero_smul]
      · rw [hb hb']
    have h2 := h1 (-t - R) q₀ fun ht => h₀ t (by linarith)
    have h3 := h1 (t - R) q₁ fun ht => h₁ t (by linarith)
    have h4 : p t x = smoothTransition (-t - R) • p t x + smoothTransition (t - R) • p t x +
        χ t • p t x := by
      simp only [χ]
      module
    refine h4.trans ((congrArg₂ (· + · + χ t • p t x) h2 h3).symm.trans ?_)
    rw [hp, smul_add, Finset.smul_sum, add_assoc _ (∑ _, _)]
    simp only [mul_smul]
    refine congrArg _ (congrArg _ (Prod.ext rfl ?_))
    simp

/-- **Homotopies of weighted paths**: for any two weighted paths with the same ends there are
equations for their convex combinations and a one-form which acts for some time only.  No
perturbations of the slices act from the time `0` to the time `1`. -/
theorem HasTimes.exists_isEquationOf_lineMap {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {W : (P.still s).Continuation X.counted X'.counted} {r r' : ℝ} (hW : HasTimes W r r')
    (h : IsWeightedPath X X' R p) (h' : IsWeightedPath X X' R' p') {φ : L → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {w : L → ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun z : L × ℝ × Y => w z.1 z.2.1 z.2.2) {C : ℝ} (hC : ∀ l t, C < |t| → w l t = 0) :
    ∃ F : (P.still s).Family L, F.HasNecks W ∧
      (∀ l, IsEquationOf F l fun t x => (1 - φ l) • p t x + φ l • p' t x + (w l t, 0)) ∧
      ∀ m, Disjoint (Ioo (0 : ℝ) 1 ×ˢ univ) (F.neckTerm m).support := by
  replace h := h.mono (le_max_left R R')
  replace h' := h'.mono (le_max_right R R')
  set N := max R R'
  have h0 := h.one_le
  obtain ⟨q₀, hq₀⟩ : ∃ q : MonopoleFloer.Field Y → MonopoleFloer.Field Y, X.perturbation = q :=
    ⟨_, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ q : MonopoleFloer.Field Y → MonopoleFloer.Field Y, X'.perturbation = q :=
    ⟨_, rfl⟩
  obtain ⟨J, _, q, β, v, hq, hβ, hβ0, hv, hv0, hp⟩ := h.exists_eq
    (fun t ht => (h.eq_left t ht).trans hq₀) fun t ht => (h.eq_right t ht).trans hq₁
  obtain ⟨J', _, q', β', v', hq', hβ', hβ0', hv', hv0', hp'⟩ := h'.exists_eq
    (fun t ht => (h'.eq_left t ht).trans hq₀) fun t ht => (h'.eq_right t ht).trans hq₁
  have hs {f : ℝ → ℝ} (hf : ∀ t, t ∈ Icc 0 1 ∨ N + 1 < |t| → f t = 0) : HasCompactSupport f :=
    .intro (K := Icc (-(N + 1)) (N + 1)) isCompact_Icc fun t ht => hf t (.inr (not_le.1 fun h1 =>
      ht (abs_le.1 h1)))
  let J₁ := (Unit ⊕ Unit) ⊕ J ⊕ J'
  let Q : J₁ → MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
    Sum.elim (Sum.elim (fun _ => q₀) fun _ => q₁) (Sum.elim q q')
  let β₁ : J₁ → ℝ → ℝ := Sum.elim (Sum.elim (fun _ t => smoothTransition (-t - N))
    fun _ t => smoothTransition (t - N)) (Sum.elim β β')
  let c₁ : J₁ → L → ℝ := Sum.elim (fun _ _ => 1) (Sum.elim (fun _ l => 1 - φ l) fun _ => φ)
  have h1 (j) : IsTame (P.datum s).isLocalFrameOn (P.datum s).field (Q j) := by
    rcases j with (j | j) | (j | j)
    exacts [(congrArg (IsTame (P.datum s).isLocalFrameOn (P.datum s).field) hq₀).mp X.isTame,
      (congrArg (IsTame (P.datum s).isLocalFrameOn (P.datum s).field) hq₁).mp X'.isTame, hq j,
      hq' j]
  have h2 (j) : ContDiff ℝ ∞ (β₁ j) := by
    rcases j with (j | j) | (j | j)
    exacts [smoothTransition.contDiff.comp (by fun_prop),
      smoothTransition.contDiff.comp (by fun_prop), hβ j, hβ' j]
  have h3 (j) : ContDiff ℝ ∞ (c₁ j) := by
    rcases j with j | (j | j)
    exacts [contDiff_const, contDiff_const.sub hφ, hφ]
  have h4 (j) : HasCompactSupport (β₁ j) ∨ ∀ l l', c₁ j l = c₁ j l' := by
    rcases j with j | (j | j)
    exacts [.inr fun _ _ => rfl, .inl (hs (hβ0 j)), .inl (hs (hβ0' j))]
  have h5 (j t) (ht : t ∈ Icc 0 1) : β₁ j t = 0 := by
    rcases j with (j | j) | (j | j)
    exacts [smoothTransition.zero_of_nonpos (by linarith [ht.1]),
      smoothTransition.zero_of_nonpos (by linarith [ht.2]), hβ0 j t (.inl ht), hβ0' j t (.inl ht)]
  have h6 (j t t') (ht : max (N + 1) C < t ∧ max (N + 1) C < t' ∨ t < -max (N + 1) C ∧
      t' < -max (N + 1) C) : β₁ j t = β₁ j t' := by
    have h7 := le_max_left (N + 1) C
    have h8 : N + 1 < |t| ∧ N + 1 < |t'| := by
      simp only [lt_abs]
      grind
    rcases j with (j | j) | (j | j)
    · rcases ht with ht | ht
      · exact (smoothTransition.zero_of_nonpos (by linarith)).trans
          (smoothTransition.zero_of_nonpos (by linarith)).symm
      · exact (smoothTransition.one_of_one_le (by linarith)).trans
          (smoothTransition.one_of_one_le (by linarith)).symm
    · rcases ht with ht | ht
      · exact (smoothTransition.one_of_one_le (by linarith)).trans
          (smoothTransition.one_of_one_le (by linarith)).symm
      · exact (smoothTransition.zero_of_nonpos (by linarith)).trans
          (smoothTransition.zero_of_nonpos (by linarith)).symm
    · exact (hβ0 j t (.inr h8.1)).trans (hβ0 j t' (.inr h8.2)).symm
    · exact (hβ0' j t (.inr h8.1)).trans (hβ0' j t' (.inr h8.2)).symm
  have h7 : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun z : L × ℝ × Y => ((1 - φ z.1) • v z.2.1 + φ z.1 • v' z.2.1 + w z.1 z.2.1) z.2.2 := by
    have h7 : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
      fun z : L × ℝ × Y => φ z.1 := hφ.contMDiff.comp contMDiff_fst
    exact (((contMDiff_const.sub h7).smul (ContMDiff.comp hv contMDiff_snd)).add
      (h7.smul (ContMDiff.comp hv' contMDiff_snd))).add hw
  have h8 (l t) (x : MonopoleFloer.Field Y) : (1 - φ l) • p t x + φ l • p' t x + (w l t, 0) =
      ∑ j, (c₁ j l * β₁ j t) • Q j x + ((1 - φ l) • v t + φ l • v' t + w l t, 0) := by
    have h8 : (((1 - φ l) • v t + φ l • v' t + w l t, 0) : MonopoleFloer.Field Y) =
        (1 - φ l) • (v t, 0) + φ l • (v' t, 0) + (w l t, 0) := Prod.ext rfl (by simp)
    have h9 : ∑ j, (c₁ j l * β₁ j t) • Q j x = (c₁ (.inl (.inl ())) l *
        β₁ (.inl (.inl ())) t) • Q (.inl (.inl ())) x + (c₁ (.inl (.inr ())) l *
          β₁ (.inl (.inr ())) t) • Q (.inl (.inr ())) x + ((1 - φ l) • ∑ j, β j t • q j x +
            φ l • ∑ j, β' j t • q' j x) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
        Fintype.sum_unique, Finset.smul_sum, Finset.smul_sum]
      simp only [smul_smul]
      rfl
    rw [h9, h8, hp, hp']
    simp only [c₁, β₁, Q, Sum.elim_inl, Sum.elim_inr]
    module
  have h9 (l t) (ht : max (N + 1) C < |t|) : (1 - φ l) • v t + φ l • v' t + w l t = 0 := by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
    rw [hv0 t h1, hv0' t h1, hC l t h2, smul_zero, smul_zero, add_zero, add_zero]
  have h10 {l t} (ht : max (N + 1) C < |t|) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (h1 : p t = q) (h2 : p' t = q) :
      (fun x => (1 - φ l) • p t x + φ l • p' t x + (w l t, 0)) = q := funext fun x => by
    rw [h1, h2, hC l t (max_lt_iff.1 ht).2]
    exact (add_zero _).trans (Convex.combo_self (sub_add_cancel 1 (φ l)) (q x))
  obtain ⟨F, hF, hFp, hFs⟩ := hW.exists_isEquationOf h1 h2 h3 h4 h7
    (p := fun l t x => (1 - φ l) • p t x + φ l • p' t x + (w l t, 0)) h8 h6 h9
    (fun l t ht => h10 (by rw [lt_abs]; right; linarith) (h.eq_left t (by
      linarith [le_max_left (N + 1) C])) (h'.eq_left t (by linarith [le_max_left (N + 1) C])))
    fun l t ht => h10 (lt_abs.2 (.inl ht)) (h.eq_right t (by linarith [le_max_left (N + 1) C]))
      (h'.eq_right t (by linarith [le_max_left (N + 1) C]))
  refine ⟨F, hF, hFp, fun m => ?_⟩
  obtain ⟨j, hj⟩ := hFs m
  rw [hj]
  refine Disjoint.set_prod_left (Disjoint.closure_right (disjoint_left.2 fun t ht ht' => ?_)
    isOpen_Ioo) _ _
  exact ht' (h5 j t ⟨ht.1.le, ht.2.le⟩)

end FurtherProofs.MonopoleKnot.DataPath
