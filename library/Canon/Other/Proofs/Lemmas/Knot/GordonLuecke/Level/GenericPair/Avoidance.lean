import Canon.Other.Proofs.Lemmas.Analysis.CoincidentJets
import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Perturbation

/-!
# Generic perturbations of a height in the level charts

For smooth heights given in the two level charts the coefficients of the perturbations that leave,
where the cutoffs are one, no bad point, no degenerate critical point with the value of another
critical point at its time and no three critical points with one value at one time are dense.

## Main definitions

* `Canon.GordonLuecke.cutoffDomain`

## Main results

* `Canon.GordonLuecke.dense_setOf_generic`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open BirthJet

variable (ψ : Bool → SphereThree → ℝ)

/-- The part of a chart near which its cutoff is one. -/
def cutoffDomain (b : Bool) : Set (ℝ × ℂ) := levelPoint b ⁻¹' interior {x | ψ b x = 1}

/-- The part is open. -/
theorem isOpen_cutoffDomain (b : Bool) : IsOpen (cutoffDomain ψ b) :=
  isOpen_interior.preimage (contMDiff_levelPoint b).continuous

variable {ψ}

/-- On the part the cutoff is one near the point. -/
theorem eventually_eq_one {b : Bool} {q : ℝ × ℂ} (hq : q ∈ cutoffDomain ψ b) :
    ∀ᶠ x in 𝓝 (levelPoint b q), ψ b x = 1 :=
  mem_of_superset (isOpen_interior.mem_nhds hq) fun _ hx =>
    interior_subset (s := {x | ψ b x = 1}) hx

/-- Functions whose difference vanishes to third order have the same second order jets. -/
private theorem jets_eq {F H : ℝ × ℂ → ℝ} {q : ℝ × ℂ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (h : VanishesToOrder 3 (fun y => F y - H y) q) (v : ℂ) :
    F q = H q ∧ spaceD F q = spaceD H q ∧ spaceD (dir v F) q = spaceD (dir v H) q := by
  set D := fun y => F y - H y with hD
  have hDs : ContDiff ℝ ∞ D := hF.sub hH
  have h1 : fderiv ℝ D q = 0 := ContinuousLinearMap.ext fun w => by
    rw [← iteratedFDeriv_one_apply fun _ => w, h.2 1 (by norm_num)]; rfl
  have h2 : fderiv ℝ (fderiv ℝ D) q = 0 := ContinuousLinearMap.ext fun w =>
    ContinuousLinearMap.ext fun w' => by
      have := iteratedFDeriv_two_apply (𝕜 := ℝ) D q ![w, w']
      rw [h.2 2 (by norm_num)] at this
      simpa using this.symm
  have hsplit : F = D + H := funext fun y => by simp [D]
  have hdD : spaceD D q = 0 := by rw [spaceD, h1, ContinuousLinearMap.zero_comp]
  have hddD : spaceD (dir v D) q = 0 := by
    have hd : DifferentiableAt ℝ (fderiv ℝ D) q :=
      (hDs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
    rw [show dir v D = fun y => fderiv ℝ D y ((0 : ℝ), v) from
        funext fun y => by simp [dir, spaceD],
      spaceD, fderiv_clm_apply hd (differentiableAt_const _), h2]
    ext u
    simp
  refine ⟨sub_eq_zero.1 (h.apply_eq_zero (by norm_num)), ?_, ?_⟩
  · rw [hsplit, spaceD_add (hDs.differentiable (by simp) q) (hH.differentiable (by simp) q), hdD,
      zero_add]
  · have h := congrArg (fun w : Target ℂ => w.2.1) (badEquations_linear true isOpen_univ
      hDs.contDiffOn hH.contDiffOn (mem_univ q) v 1)
    simp only [badEquations, one_smul, Prod.snd_add, Prod.fst_add, hddD, zero_add] at h
    rw [hsplit, h]

variable (hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
  (hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b))
include hψ hsupp

/-- A perturbation is smooth in each chart. -/
theorem contDiff_chartPerturbation (b : Bool) (c : Parameters) :
    ContDiff ℝ ∞ (chartPerturbation ψ b c) :=
  ((contMDiff_perturbation hψ hsupp c).comp (contMDiff_levelPoint b)).contDiff

variable {B : Bool → ℝ × ℂ → ℝ}

/-- The coefficients of the perturbations which are generic where the cutoffs are one are
dense. -/
theorem dense_setOf_generic (hB : ∀ b, ContDiffOn ℝ ∞ (B b) (cutoffDomain ψ b)) :
    Dense {c : Parameters |
      (∀ b, ∀ q ∈ cutoffDomain ψ b, ¬ IsBadJet (B b + chartPerturbation ψ b c) q) ∧
      (∀ b b' t y y', (t, y) ∈ cutoffDomain ψ b → (t, y') ∈ cutoffDomain ψ b' →
        levelPoint b (t, y) ≠ levelPoint b' (t, y') →
        ∀ v, IsDegenerateJet (B b + chartPerturbation ψ b c) (t, y) v →
          spaceD (B b' + chartPerturbation ψ b' c) (t, y') = 0 →
          (B b + chartPerturbation ψ b c) (t, y) ≠ (B b' + chartPerturbation ψ b' c) (t, y')) ∧
      ∀ b b' b'' t y y' y'', (t, y) ∈ cutoffDomain ψ b → (t, y') ∈ cutoffDomain ψ b' →
        (t, y'') ∈ cutoffDomain ψ b'' → levelPoint b (t, y) ≠ levelPoint b' (t, y') →
        levelPoint b' (t, y') ≠ levelPoint b'' (t, y'') →
        levelPoint b (t, y) ≠ levelPoint b'' (t, y'') →
        spaceD (B b + chartPerturbation ψ b c) (t, y) = 0 →
        spaceD (B b' + chartPerturbation ψ b' c) (t, y') = 0 →
        spaceD (B b'' + chartPerturbation ψ b'' c) (t, y'') = 0 →
        (B b + chartPerturbation ψ b c) (t, y) = (B b' + chartPerturbation ψ b' c) (t, y') →
        (B b' + chartPerturbation ψ b' c) (t, y') ≠
          (B b'' + chartPerturbation ψ b'' c) (t, y'')} := by
  classical
  let Λ := chartPerturbation ψ
  have hU := isOpen_cutoffDomain ψ
  have hΛ : ∀ b c, ContDiff ℝ ∞ (Λ b c) := contDiff_chartPerturbation hψ hsupp
  have hΛ' : ∀ b c, ContDiffOn ℝ ∞ (Λ b c) (cutoffDomain ψ b) := fun b c => (hΛ b c).contDiffOn
  have hP : 0 < finrank ℝ Parameters := by
    have : Nontrivial Separators := nontrivial_of_ne ⟨fun _ => 1, polyFunctions.const_mem 1 _⟩ 0
      fun h => one_ne_zero (congrFun (congrArg Subtype.val h) 0)
    have : Nontrivial Pieces := nontrivial_of_ne ⟨fun _ => 1, polyFunctions.const_mem 1 _⟩ 0
      fun h => one_ne_zero (congrFun (congrArg Subtype.val h) 0)
    have : Nonempty (Fin (finrank ℝ Separators)) := Fin.pos_iff_nonempty.1 finrank_pos
    have : Nonempty (Fin (finrank ℝ Pieces)) := Fin.pos_iff_nonempty.1 finrank_pos
    exact finrank_pos
  have hlp := fun b => (contMDiff_levelPoint b).continuous
  -- the three exceptional sets
  let bad₁ : Bool → Set Parameters := fun b =>
    {c | ∃ q ∈ cutoffDomain ψ b, IsBadJet (B b + Λ b c) q}
  have h₁ : ∀ b, dimH (bad₁ b) < finrank ℝ Parameters := fun b =>
    dimH_setOf_exists_isBadJet_lt (b := fun _ => (1 : ℝ)) (hU b) (hB b) (hΛ' b) contDiff_const
      (fun _ _ => one_ne_zero) (fun z hz p p' => by
        obtain ⟨m, hm⟩ := exists_polyPiece_eq (cubic_mem_pieces p p')
        obtain ⟨c, hc⟩ := exists_chartPerturbation_eventuallyEq (eventually_eq_one hz) m
        exact ⟨c, hc.trans (EventuallyEq.of_eq (hm.trans (funext fun y => (one_mul _).symm)))⟩) hP
  let O₂ : Bool × Bool → Set (ℝ × ℂ × ℂ) := fun i => {x | ((x.1, x.2.1) ∈ cutoffDomain ψ i.1 ∧
    (x.1, x.2.2) ∈ cutoffDomain ψ i.2) ∧ levelPoint i.1 (x.1, x.2.1) ≠ levelPoint i.2 (x.1, x.2.2)}
  let bad₂ : Bool × Bool → Set Parameters := fun i => {c | ∃ x ∈ O₂ i, ∃ v,
    IsDegenerateJet (B i.1 + Λ i.1 c) (x.1, x.2.1) v ∧
    spaceD (B i.2 + Λ i.2 c) (x.1, x.2.2) = 0 ∧
    (B i.1 + Λ i.1 c) (x.1, x.2.1) = (B i.2 + Λ i.2 c) (x.1, x.2.2)}
  have h₂ : ∀ i, dimH (bad₂ i) < finrank ℝ Parameters := fun i => by
    refine dimH_setOf_exists_degenerate_pair_lt (hU i.1) (hU i.2) (hB _) (hB _) (hΛ' _) (hΛ' _)
      ((((hU i.1).preimage (f := fun x : ℝ × ℂ × ℂ => (x.1, x.2.1)) (by fun_prop)).inter
        ((hU i.2).preimage (f := fun x : ℝ × ℂ × ℂ => (x.1, x.2.2)) (by fun_prop))).inter
          (isOpen_ne_fun ((hlp i.1).comp (by fun_prop)) ((hlp i.2).comp (by fun_prop))))
      (fun x hx => hx.1.1) (fun x hx => hx.1.2) (fun x hx v hv ξ η ζ a => ?_) hP
    obtain ⟨m₁, hm₁⟩ := exists_polyPiece_jet (x.1, x.2.1) hv 0 ξ η
    obtain ⟨m₂, hm₂⟩ := exists_polyPiece_jet (x.1, x.2.2) hv a ζ 0
    obtain ⟨c, hc⟩ := exists_chartPerturbation_vanishes hψ hsupp (k := 2) (by norm_num)
      (b := ![i.1, i.2]) (q := ![(x.1, x.2.1), (x.1, x.2.2)]) (fun l l' h => by
        fin_cases l <;> fin_cases l' <;>
          first | rfl | exact absurd h hx.2 | exact absurd h.symm hx.2)
      (fun l => by fin_cases l <;> [exact eventually_eq_one hx.1.1; exact eventually_eq_one hx.1.2])
      ![m₁, m₂]
    obtain ⟨a₁, b₁, c₁⟩ := jets_eq (q := (x.1, x.2.1)) (hΛ i.1 c) (contDiff_polyPiece m₁) (hc 0) v
    obtain ⟨a₂, b₂, -⟩ := jets_eq (q := (x.1, x.2.2)) (hΛ i.2 c)
      (contDiff_polyPiece m₂) (hc 1) v
    exact ⟨c, b₁.trans hm₁.2.1, c₁.trans hm₁.2.2, b₂.trans hm₂.2.1,
      by rw [a₁, a₂, hm₁.1, hm₂.1, sub_zero]⟩
  let O₃ : Bool × Bool × Bool → Set (ℝ × ℂ × ℂ × ℂ) := fun i => {x |
    ((x.1, x.2.1) ∈ cutoffDomain ψ i.1 ∧ (x.1, x.2.2.1) ∈ cutoffDomain ψ i.2.1 ∧
      (x.1, x.2.2.2) ∈ cutoffDomain ψ i.2.2) ∧
    levelPoint i.1 (x.1, x.2.1) ≠ levelPoint i.2.1 (x.1, x.2.2.1) ∧
    levelPoint i.2.1 (x.1, x.2.2.1) ≠ levelPoint i.2.2 (x.1, x.2.2.2) ∧
    levelPoint i.1 (x.1, x.2.1) ≠ levelPoint i.2.2 (x.1, x.2.2.2)}
  let bad₃ : Bool × Bool × Bool → Set Parameters := fun i => {c | ∃ x ∈ O₃ i,
    spaceD (B i.1 + Λ i.1 c) (x.1, x.2.1) = 0 ∧
    spaceD (B i.2.1 + Λ i.2.1 c) (x.1, x.2.2.1) = 0 ∧
    spaceD (B i.2.2 + Λ i.2.2 c) (x.1, x.2.2.2) = 0 ∧
    (B i.1 + Λ i.1 c) (x.1, x.2.1) = (B i.2.1 + Λ i.2.1 c) (x.1, x.2.2.1) ∧
    (B i.2.1 + Λ i.2.1 c) (x.1, x.2.2.1) = (B i.2.2 + Λ i.2.2 c) (x.1, x.2.2.2)}
  have h₃ : ∀ i, dimH (bad₃ i) < finrank ℝ Parameters := fun i => by
    refine dimH_setOf_exists_triple_lt (hU i.1) (hU i.2.1) (hB _) (hB _) (hΛ' _) (hΛ' _)
      (hU i.2.2) (hB _) (hΛ' _)
      ((((hU i.1).preimage (f := fun x : ℝ × ℂ × ℂ × ℂ => (x.1, x.2.1)) (by fun_prop)).inter
        (((hU i.2.1).preimage (f := fun x : ℝ × ℂ × ℂ × ℂ => (x.1, x.2.2.1)) (by fun_prop)).inter
          ((hU i.2.2).preimage (f := fun x : ℝ × ℂ × ℂ × ℂ => (x.1, x.2.2.2))
            (by fun_prop)))).inter
        ((isOpen_ne_fun ((hlp i.1).comp (by fun_prop)) ((hlp i.2.1).comp (by fun_prop))).inter
          ((isOpen_ne_fun ((hlp i.2.1).comp (by fun_prop)) ((hlp i.2.2).comp (by fun_prop))).inter
            (isOpen_ne_fun ((hlp i.1).comp (by fun_prop)) ((hlp i.2.2).comp (by fun_prop))))))
      (fun x hx => hx.1.1) (fun x hx => hx.1.2.1) (fun x hx => hx.1.2.2)
      (fun x hx ξ η ζ a a' => ?_) hP
    obtain ⟨m₁, hm₁⟩ := exists_polyPiece_jet (x.1, x.2.1) one_ne_zero 0 ξ 0
    obtain ⟨m₂, hm₂⟩ := exists_polyPiece_jet (x.1, x.2.2.1) one_ne_zero a η 0
    obtain ⟨m₃, hm₃⟩ := exists_polyPiece_jet (x.1, x.2.2.2) one_ne_zero (a + a') ζ 0
    obtain ⟨c, hc⟩ := exists_chartPerturbation_vanishes hψ hsupp (k := 3) le_rfl
      (b := ![i.1, i.2.1, i.2.2]) (q := ![(x.1, x.2.1), (x.1, x.2.2.1), (x.1, x.2.2.2)])
      (fun l l' h => by
        obtain ⟨n₁, n₂, n₃⟩ := hx.2
        fin_cases l <;> fin_cases l' <;> first
          | rfl
          | exact absurd h n₁
          | exact absurd h n₂
          | exact absurd h n₃
          | exact absurd h.symm n₁
          | exact absurd h.symm n₂
          | exact absurd h.symm n₃)
      (fun l => by
        fin_cases l <;>
          [exact eventually_eq_one hx.1.1; exact eventually_eq_one hx.1.2.1;
            exact eventually_eq_one hx.1.2.2])
      ![m₁, m₂, m₃]
    obtain ⟨a₁, b₁, -⟩ := jets_eq (q := (x.1, x.2.1)) (hΛ i.1 c) (contDiff_polyPiece m₁) (hc 0) 1
    obtain ⟨a₂, b₂, -⟩ := jets_eq (q := (x.1, x.2.2.1)) (hΛ i.2.1 c)
      (contDiff_polyPiece m₂) (hc 1) 1
    obtain ⟨a₃, b₃, -⟩ := jets_eq (q := (x.1, x.2.2.2)) (hΛ i.2.2 c)
      (contDiff_polyPiece m₃) (hc 2) 1
    exact ⟨c, b₁.trans hm₁.2.1, b₂.trans hm₂.2.1, b₃.trans hm₃.2.1,
      by rw [a₁, a₂, hm₁.1, hm₂.1, sub_zero],
      by rw [a₂, a₃, hm₂.1, hm₃.1, add_sub_cancel_left]⟩
  let s : Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) → Set Parameters :=
    Sum.elim bad₁ (Sum.elim bad₂ bad₃)
  refine (dense_compl_iUnion_of_dimH_lt (s := s) ?_).mono fun c hc => ?_
  · rintro (b | i | i)
    exacts [h₁ b, h₂ i, h₃ i]
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hc
  refine ⟨fun b q hq h => hc (.inl b) ⟨q, hq, h⟩, fun b b' t y y' hy hy' hne v hv h' he => ?_,
    fun b b' b'' t y y' y'' hy hy' hy'' n₁ n₂ n₃ e e' e'' he he' => ?_⟩
  · exact hc (.inr (.inl (b, b'))) ⟨(t, y, y'), ⟨⟨hy, hy'⟩, hne⟩, v, hv, h', he⟩
  · exact hc (.inr (.inr (b, b', b'')))
      ⟨(t, y, y', y''), ⟨⟨hy, hy', hy''⟩, n₁, n₂, n₃⟩, e, e', e'', he, he'⟩

end Canon.GordonLuecke

end
