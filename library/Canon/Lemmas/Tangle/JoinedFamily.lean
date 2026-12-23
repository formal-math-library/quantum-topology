/-
Smooth families of tangles, one after the other.
-/
import Canon.Lemmas.Tangle.Family

/-!
# Joining smooth families

Two smooth families are joined in time, where the first one stops before the second one starts.  A
smooth family of tangles may first be parametrised in such a way that it starts at any
parametrisation of its first member.

## Main definitions

* `TangleB.join F G`: the family `F`, followed by the family `G`.

## Main results

* `TangleB.contDiff_join`, `TangleB.IsSmoothFamily.join`: joined families are smooth.
* `TangleB.IsSmoothFamily.exists_reparam`: another parametrisation of a family.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace TangleB

section Join

variable {α β : Type*} (F G : ℝ → α)

/-- The family `F`, followed by the family `G`. -/
def join (s : ℝ) : α :=
  if s ≤ 1 / 2 then F (2 * s).smoothTransition else G (2 * s - 1).smoothTransition

theorem join_zero : join F G 0 = F 0 := by
  simp [join]

theorem join_one : join F G 1 = G 1 := by
  norm_num [join]

variable {F G}

theorem join_induction {P : α → Prop} (hF : ∀ s, P (F s)) (hG : ∀ s, P (G s)) (s : ℝ) :
    P (join F G s) := by
  unfold join
  split_ifs
  exacts [hF _, hG _]

theorem apply_join (f : α → β) (s : ℝ) : f (join F G s) = join (f ∘ F) (f ∘ G) s :=
  apply_ite f _ _ _

end Join

/-- A smooth family is joined to one that starts where it ends. -/
theorem contDiff_join {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : ℝ → E → V}
    (hF : ContDiff ℝ ∞ fun p : ℝ × E => F p.1 p.2) (hG : ContDiff ℝ ∞ fun p : ℝ × E => G p.1 p.2)
    (h : F 1 = G 0) : ContDiff ℝ ∞ fun p : ℝ × E => join F G p.1 p.2 := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have e : (fun p : ℝ × E => join F G p.1 p.2) = fun p : ℝ × E =>
      F (2 * p.1).smoothTransition p.2 + (G (2 * p.1 - 1).smoothTransition p.2 - G 0 p.2) := by
    funext p
    unfold join
    split_ifs with hp
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * p.1 - 1) (by linarith), sub_self, add_zero]
    · rw [Real.smoothTransition.one_of_one_le (x := 2 * p.1) (by linarith), h, add_sub_cancel]
  rw [e]
  exact (hF.comp ((hσ.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add
    ((hG.comp ((hσ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
      contDiff_snd)).sub (hG.comp (contDiff_const.prodMk contDiff_snd)))

variable {a c : ℕ} {F G : ℝ → TangleB a c}

theorem IsSmoothFamily.join (hF : IsSmoothFamily F) (hG : IsSmoothFamily G) (h : F 1 = G 0) :
    IsSmoothFamily (join F G) := by
  have hw : ∀ s, (TangleB.join F G s).width = (F 0).width :=
    join_induction (P := fun T : TangleB a c => T.width = (F 0).width) (fun s => hF.width_eq s 0)
      fun s => (hG.width_eq s 0).trans (by rw [← h, hF.width_eq 1 0])
  have hh : ∀ s, (TangleB.join F G s).height = (F 0).height :=
    join_induction (P := fun T : TangleB a c => T.height = (F 0).height)
      (fun s => hF.height_eq s 0) fun s => (hG.height_eq s 0).trans (by
        rw [← h, hF.height_eq 1 0])
  refine .of_forall (fun s => (hw s).trans (hw 0).symm) (fun s => (hh s).trans (hh 0).symm)
    (fun i => ?_) fun j => ?_
  · simp only [apply_join (fun T : TangleB a c => T.arc i)]
    exact contDiff_join (hF.contDiff_arc i) (hG.contDiff_arc i) (by rw [comp_apply, h, comp_apply])
  · simp only [apply_join (fun T : TangleB a c => T.circle j)]
    exact contDiff_join (hF.contDiff_circle j) (hG.contDiff_circle j)
      (by rw [comp_apply, h, comp_apply])

/-- A smooth family can be parametrised in such a way that it starts at any parametrisation of its
first member. -/
theorem IsSmoothFamily.exists_reparam (hG : IsSmoothFamily G) {T : TangleB a c}
    (h : T.IsReparam (G 0)) :
    ∃ G' : ℝ → TangleB a c, IsSmoothFamily G' ∧ G' 0 = T ∧ ∀ s, (G s).IsReparam (G' s) := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  have hφ := fun i => (h.arc_diffeo i).invFun
  have hψ := fun j => (h.circle_diffeo j).invFun
  have h0 : ∀ i, invFun (φ i) 0 = 0 := fun i => (h.arc_diffeo i).invFun_zero (h.arc_zero i)
  have h1 : ∀ i, invFun (φ i) 1 = 1 := fun i => by
    simpa [h.arc_one] using (h.arc_diffeo i).invFun_apply 1
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (G 0).arc (σ i) (invFun (φ i) t) = T.arc i t :=
    fun i t ht => by
      rw [h.arc_eq i ((hφ i).mem_Icc (h0 i) (h1 i) ht), (h.arc_diffeo i).apply_invFun]
  have hc : ∀ j t, (G 0).circle (τ j) (invFun (ψ j) t) = T.circle j t := fun j t => by
    rw [h.circle_eq j, (h.circle_diffeo j).apply_invFun]
  have hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc i p.2 +
      ((G p.1).arc (σ i) (invFun (φ i) p.2) - (G 0).arc (σ i) (invFun (φ i) p.2)) := fun i =>
    ((T.arc_contDiff i).comp contDiff_snd).add
      (((hG.contDiff_arc (σ i)).comp (contDiff_fst.prodMk ((hφ i).contDiff.comp contDiff_snd))).sub
        ((hG.contDiff_arc (σ i)).comp
          (contDiff_const.prodMk ((hφ i).contDiff.comp contDiff_snd))))
  have H : ∀ s, (G s).IsReparamOf T.width T.height
      (fun i t => T.arc i t + ((G s).arc (σ i) (invFun (φ i) t) -
        (G 0).arc (σ i) (invFun (φ i) t))) fun j t => (G s).circle (τ j) (invFun (ψ j) t) := by
    refine fun s => ⟨σ.symm, τ.symm, fun k => invFun (φ (σ.symm k)),
      fun l => invFun (ψ (τ.symm l)), (hG.width_eq s 0).trans h.width_eq.symm,
      (hG.height_eq s 0).trans h.height_eq.symm,
      fun k => ⟨hφ _, h0 _, h1 _, fun t ht => ?_⟩, fun l => ⟨hψ _,
        (h.circle_diffeo _).invFun_add_one (h.circle_add_one _), fun t => ?_⟩⟩
    · have e := ha (σ.symm k) t ht
      rw [Equiv.apply_symm_apply] at e
      simp only [Equiv.apply_symm_apply, e, add_sub_cancel]
    · simp only [Equiv.apply_symm_apply]
  refine ⟨fun s => mkOfReparam T.width T.height _ _ (fun i => (hA i).comp
      (contDiff_const.prodMk contDiff_id)) ⟨_, H s⟩, isSmoothFamily_mkOfReparam _ _ _
        (fun s => ⟨_, H s⟩) hA fun j => (hG.contDiff_circle (τ j)).comp
          (contDiff_fst.prodMk ((hψ j).contDiff.comp contDiff_snd)),
    ext_of rfl rfl (fun i t => ?_) (fun j t => hc j t), fun s => isReparam_mkOfReparam _ _ (H s)⟩
  exact (congrArg (T.arc i t + ·) (sub_self _)).trans (add_zero _)

end TangleB

end
