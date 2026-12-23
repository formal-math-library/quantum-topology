/-
Smooth one-parameter families of tangles: constant families, change of the parameter of the
family, families built with `TangleB.mkOfReparam`, rescaled families, and the concatenation of two
families, which is behind the transitivity of isotopy.
-/
import Canon.Lemmas.Tangle.Rescale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Clauses of the definitions -/

section Clauses

variable {F : ℝ → TangleB a c}

/-- All members of a smooth family have the same width. -/
theorem IsSmoothFamily.width_eq (hF : IsSmoothFamily F) (s s' : ℝ) :
    (F s).width = (F s').width :=
  (hF.1 s).trans (hF.1 s').symm

/-- All members of a smooth family have the same height. -/
theorem IsSmoothFamily.height_eq (hF : IsSmoothFamily F) (s s' : ℝ) :
    (F s).height = (F s').height :=
  (hF.2.1 s).trans (hF.2.1 s').symm

/-- The arcs of a smooth family are jointly smooth. -/
theorem IsSmoothFamily.contDiff_arc (hF : IsSmoothFamily F) (i : Fin a) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2 :=
  hF.2.2.1 i

/-- The closed components of a smooth family are jointly smooth. -/
theorem IsSmoothFamily.contDiff_circle (hF : IsSmoothFamily F) (j : Fin c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2 :=
  hF.2.2.2 j

/-- A smooth family, clause by clause. -/
theorem IsSmoothFamily.of_forall (hw : ∀ s, (F s).width = (F 0).width)
    (hh : ∀ s, (F s).height = (F 0).height)
    (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) : IsSmoothFamily F :=
  ⟨hw, hh, hA, hC⟩

/-- In a family with fixed end points the initial points of the arcs do not move. -/
theorem HasFixedEnds.arc_zero (hE : HasFixedEnds F) (s s' : ℝ) (i : Fin a) :
    (F s).arc i 0 = (F s').arc i 0 :=
  (hE s i).1.trans (hE s' i).1.symm

/-- In a family with fixed end points the final points of the arcs do not move. -/
theorem HasFixedEnds.arc_one (hE : HasFixedEnds F) (s s' : ℝ) (i : Fin a) :
    (F s).arc i 1 = (F s').arc i 1 :=
  (hE s i).2.trans (hE s' i).2.symm

/-- A family with fixed end points, clause by clause. -/
theorem HasFixedEnds.of_forall (h0 : ∀ s i, (F s).arc i 0 = (F 0).arc i 0)
    (h1 : ∀ s i, (F s).arc i 1 = (F 0).arc i 1) : HasFixedEnds F :=
  fun s i => ⟨h0 s i, h1 s i⟩

end Clauses

/-! ### Constant families and change of the parameter -/

/-- The constant family at a tangle is a smooth family. -/
theorem isSmoothFamily_const (T : TangleB a c) : IsSmoothFamily fun _ => T :=
  IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) (fun j => (T.circle_contDiff j).comp contDiff_snd)

/-- The constant family at a tangle has fixed end points. -/
theorem hasFixedEnds_const (T : TangleB a c) : HasFixedEnds fun _ => T :=
  HasFixedEnds.of_forall (fun _ _ => rfl) (fun _ _ => rfl)

/-- A smooth family composed with a smooth change of its parameter is a smooth family. -/
theorem IsSmoothFamily.comp {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) : IsSmoothFamily fun s => F (ρ s) :=
  IsSmoothFamily.of_forall (fun _ => hF.width_eq _ _) (fun _ => hF.height_eq _ _)
    (fun i => (hF.contDiff_arc i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd))
    (fun j => (hF.contDiff_circle j).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd))

/-- A family with fixed end points composed with a change of its parameter has fixed end
points. -/
theorem HasFixedEnds.comp {F : ℝ → TangleB a c} (hE : HasFixedEnds F) (ρ : ℝ → ℝ) :
    HasFixedEnds fun s => F (ρ s) :=
  HasFixedEnds.of_forall (fun _ i => hE.arc_zero _ _ i) (fun _ i => hE.arc_one _ _ i)

/-! ### Families of reparametrised and of rescaled tangles -/

/-- A family of tangles all built by `TangleB.mkOfReparam` from jointly smooth component maps is
a smooth family. -/
theorem isSmoothFamily_mkOfReparam {w h : ℝ} (A : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (C : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ) (harc : ∀ s i, ContDiff ℝ ∞ (A s i))
    (H : ∀ s, ∃ T : TangleB a c, T.IsReparamOf w h (A s) (C s))
    (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i p.2)
    (hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 j p.2) :
    IsSmoothFamily fun s => mkOfReparam w h (A s) (C s) (harc s) (H s) :=
  IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) hA hC

/-- A family of tangles built by `TangleB.mkOfReparam` has fixed end points as soon as the values
of its arcs at `0` and `1` do not depend on the parameter. -/
theorem hasFixedEnds_mkOfReparam {w h : ℝ} (A : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (C : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ) (harc : ∀ s i, ContDiff ℝ ∞ (A s i))
    (H : ∀ s, ∃ T : TangleB a c, T.IsReparamOf w h (A s) (C s))
    (h0 : ∀ s i, A s i 0 = A 0 i 0) (h1 : ∀ s i, A s i 1 = A 0 i 1) :
    HasFixedEnds fun s => mkOfReparam w h (A s) (C s) (harc s) (H s) :=
  HasFixedEnds.of_forall h0 h1

/-- Rescaling every member of a smooth family gives a smooth family. -/
theorem IsSmoothFamily.rescale {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    IsSmoothFamily fun s => (F s).rescale f g hf hg hf0 hg0 :=
  IsSmoothFamily.of_forall (fun s => congrArg f (hF.width_eq s 0))
    (fun s => congrArg g (hF.height_eq s 0)) (fun i => contDiff_scale hf hg (hF.contDiff_arc i))
    (fun j => contDiff_scale hf hg (hF.contDiff_circle j))

/-- Rescaling every member of a family with fixed end points gives a family with fixed end
points. -/
theorem HasFixedEnds.rescale {F : ℝ → TangleB a c} (hE : HasFixedEnds F) {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasFixedEnds fun s => (F s).rescale f g hf hg hf0 hg0 := by
  refine HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_)
  · show (f ((F s).arc i 0).1, ((F s).arc i 0).2.1, g ((F s).arc i 0).2.2) = _
    rw [hE.arc_zero s 0 i]
    rfl
  · show (f ((F s).arc i 1).1, ((F s).arc i 1).2.1, g ((F s).arc i 1).2.2) = _
    rw [hE.arc_one s 0 i]
    rfl

/-! ### Concatenation -/

/-- Concatenating two smooth families of tangles: if the family `F` ends, up to
reparametrisation, where the family `G` starts, then some smooth family starts at `F 0` and ends,
up to reparametrisation, at `G 1`; it has fixed end points if `F` and `G` have, and each of its
members is a reparametrisation of a member of `F` or of a member of `G`. -/
theorem IsSmoothFamily.exists_concat_members {F G : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) (hR : (F 1).IsReparam (G 0)) :
    ∃ H : ℝ → TangleB a c, IsSmoothFamily H ∧ H 0 = F 0 ∧ (H 1).IsReparam (G 1) ∧
      (HasFixedEnds F → HasFixedEnds G → HasFixedEnds H) ∧
      ∀ s, (∃ u, (F u).IsReparam (H s)) ∨ ∃ u, (G u).IsReparam (H s) := by
  obtain ⟨σ, τ, φ, ψ, hR⟩ := hR
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the inverse parameter changes
  have hφ' : ∀ i, IsIncrDiffeo (Function.invFun (φ i)) := fun i => (hR.arc_diffeo i).invFun
  have hψ' : ∀ j, IsIncrDiffeo (Function.invFun (ψ j)) := fun j => (hR.circle_diffeo j).invFun
  have hφ0 : ∀ i, Function.invFun (φ i) 0 = 0 := fun i =>
    (hR.arc_diffeo i).invFun_zero (hR.arc_zero i)
  have hφ1 : ∀ i, Function.invFun (φ i) 1 = 1 := fun i => by
    conv_lhs => rw [← hR.arc_one i]
    exact (hR.arc_diffeo i).invFun_apply 1
  -- the component maps of the concatenated family
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ, ∀ s i t, A' s i t =
      (F (Real.smoothTransition (2 * s))).arc i t +
      ((G (Real.smoothTransition (2 * s - 1))).arc (σ i) (Function.invFun (φ i) t) -
        (G 0).arc (σ i) (Function.invFun (φ i) t)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ, ∀ s j t, C' s j t =
      (F (Real.smoothTransition (2 * s))).circle j t +
      ((G (Real.smoothTransition (2 * s - 1))).circle (τ j) (Function.invFun (ψ j) t) -
        (G 0).circle (τ j) (Function.invFun (ψ j) t)) := ⟨_, fun _ _ _ => rfl⟩
  -- where `F` ends and `G` starts
  have hcorr : ∀ i : Fin a, ∀ t ∈ Icc (0 : ℝ) 1,
      (G 0).arc (σ i) (Function.invFun (φ i) t) = (F 1).arc i t := by
    intro i t ht
    rw [hR.arc_eq i ((hφ' i).mem_Icc (hφ0 i) (hφ1 i) ht), (hR.arc_diffeo i).apply_invFun]
  have hcirc : ∀ (j : Fin c) (t : ℝ),
      (G 0).circle (τ j) (Function.invFun (ψ j) t) = (F 1).circle j t := by
    intro j t
    rw [hR.circle_eq j, (hR.circle_diffeo j).apply_invFun]
  -- joint smoothness
  have h_a : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1) :=
    hρ.comp (contDiff_const.mul contDiff_fst)
  have h_b : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1 - 1) :=
    hρ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hA'j : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A' p.1 i p.2 := by
    intro i
    have e : (fun p : ℝ × ℝ => A' p.1 i p.2) = fun p : ℝ × ℝ =>
        (F (Real.smoothTransition (2 * p.1))).arc i p.2 +
        ((G (Real.smoothTransition (2 * p.1 - 1))).arc (σ i) (Function.invFun (φ i) p.2) -
          (G 0).arc (σ i) (Function.invFun (φ i) p.2)) :=
      funext fun p => hA' _ _ _
    rw [e]
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Function.invFun (φ i) p.2 :=
      (hφ' i).contDiff.comp contDiff_snd
    exact ((hF.contDiff_arc i).comp (h_a.prodMk contDiff_snd)).add
      (((hG.contDiff_arc (σ i)).comp (h_b.prodMk h2)).sub
        ((hG.contDiff_arc (σ i)).comp (contDiff_const.prodMk h2)))
  have hC'j : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C' p.1 j p.2 := by
    intro j
    have e : (fun p : ℝ × ℝ => C' p.1 j p.2) = fun p : ℝ × ℝ =>
        (F (Real.smoothTransition (2 * p.1))).circle j p.2 +
        ((G (Real.smoothTransition (2 * p.1 - 1))).circle (τ j) (Function.invFun (ψ j) p.2) -
          (G 0).circle (τ j) (Function.invFun (ψ j) p.2)) :=
      funext fun p => hC' _ _ _
    rw [e]
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Function.invFun (ψ j) p.2 :=
      (hψ' j).contDiff.comp contDiff_snd
    exact ((hF.contDiff_circle j).comp (h_a.prodMk contDiff_snd)).add
      (((hG.contDiff_circle (τ j)).comp (h_b.prodMk h2)).sub
        ((hG.contDiff_circle (τ j)).comp (contDiff_const.prodMk h2)))
  have harc : ∀ s i, ContDiff ℝ ∞ (A' s i) := fun s i =>
    (hA'j i).comp (contDiff_const.prodMk contDiff_id)
  -- in the first half of the time the family runs through `F`
  have early : ∀ s : ℝ, s ≤ 1 / 2 →
      (F (Real.smoothTransition (2 * s))).IsReparamOf (F 0).width (F 0).height (A' s) (C' s) := by
    intro s hs
    have hb0 : Real.smoothTransition (2 * s - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun _ t => t, hF.width_eq _ _,
      hF.height_eq _ _, fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun t => ?_⟩⟩
    · rw [Equiv.refl_apply, hA', hb0, sub_self, add_zero]
    · rw [Equiv.refl_apply, hC', hb0, sub_self, add_zero]
  -- in the second half it runs through `G`, reparametrised
  have late : ∀ s : ℝ, 1 / 2 ≤ s →
      (G (Real.smoothTransition (2 * s - 1))).IsReparamOf (F 0).width (F 0).height (A' s)
        (C' s) := by
    intro s hs
    have ha1 : Real.smoothTransition (2 * s) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    refine ⟨σ.symm, τ.symm, fun k => Function.invFun (φ (σ.symm k)),
      fun l => Function.invFun (ψ (τ.symm l)),
      (hG.width_eq _ 0).trans (hR.width_eq.symm.trans (hF.width_eq 1 0)),
      (hG.height_eq _ 0).trans (hR.height_eq.symm.trans (hF.height_eq 1 0)),
      fun k => ⟨hφ' _, hφ0 _, hφ1 _, fun t ht => ?_⟩,
      fun l => ⟨hψ' _, (hR.circle_diffeo _).invFun_add_one (hR.circle_add_one _), fun t => ?_⟩⟩
    · rw [hA', ha1, hcorr _ t ht, Equiv.apply_symm_apply]
      abel
    · rw [hC', ha1, hcirc _ t, Equiv.apply_symm_apply]
      abel
  have H : ∀ s, ∃ T : TangleB a c, T.IsReparamOf (F 0).width (F 0).height (A' s) (C' s) := by
    intro s
    rcases le_total s (1 / 2) with hs | hs
    · exact ⟨_, early s hs⟩
    · exact ⟨_, late s hs⟩
  -- the member at parameter `0` is `F 0`
  have e1 : Real.smoothTransition (2 * 0) = 0 := by
    rw [mul_zero, Real.smoothTransition.zero]
  have e2 : Real.smoothTransition (2 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have key0 : ∀ (i : Fin a) (t : ℝ), A' 0 i t = (F 0).arc i t := by
    intro i t
    rw [hA', e1, e2, sub_self, add_zero]
  have keyc0 : ∀ (j : Fin c) (t : ℝ), C' 0 j t = (F 0).circle j t := by
    intro j t
    rw [hC', e1, e2, sub_self, add_zero]
  -- the member at parameter `1` is a reparametrisation of `G 1`
  have e3 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have key1 : (G 1).IsReparamOf (F 0).width (F 0).height (A' 1) (C' 1) := by
    have h := late 1 (by norm_num)
    rw [e3] at h
    exact h
  refine ⟨fun s => mkOfReparam (F 0).width (F 0).height (A' s) (C' s) (harc s) (H s),
    isSmoothFamily_mkOfReparam A' C' harc H hA'j hC'j, ?_, ?_, ?_, fun s => ?_⟩
  · exact ext_of rfl rfl (fun i t => key0 i t) (fun j t => keyc0 j t)
  · exact (isReparam_mkOfReparam (harc 1) (H 1) key1).symm
  · intro hE hE'
    have end0 : ∀ s i, A' s i 0 = (F 0).arc i 0 := by
      intro s i
      rw [hA', hφ0, hE'.arc_zero _ 0 (σ i), sub_self, add_zero, hE.arc_zero _ 0 i]
    have end1 : ∀ s i, A' s i 1 = (F 0).arc i 1 := by
      intro s i
      rw [hA', hφ1, hE'.arc_one _ 0 (σ i), sub_self, add_zero, hE.arc_one _ 0 i]
    exact hasFixedEnds_mkOfReparam A' C' harc H (fun s i => by rw [end0 s i, end0 0 i])
      (fun s i => by rw [end1 s i, end1 0 i])
  · rcases le_total s (1 / 2) with hs | hs
    · exact Or.inl ⟨_, isReparam_mkOfReparam (harc s) (H s) (early s hs)⟩
    · exact Or.inr ⟨_, isReparam_mkOfReparam (harc s) (H s) (late s hs)⟩

/-- Concatenating two smooth families of tangles: if the family `F` ends, up to
reparametrisation, where the family `G` starts, then some smooth family starts at `F 0` and ends,
up to reparametrisation, at `G 1`; it has fixed end points if `F` and `G` have. -/
theorem IsSmoothFamily.exists_concat {F G : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) (hR : (F 1).IsReparam (G 0)) :
    ∃ H : ℝ → TangleB a c, IsSmoothFamily H ∧ H 0 = F 0 ∧ (H 1).IsReparam (G 1) ∧
      (HasFixedEnds F → HasFixedEnds G → HasFixedEnds H) := by
  obtain ⟨H, hH, h0, h1, hE, -⟩ := hF.exists_concat_members hG hR
  exact ⟨H, hH, h0, h1, hE⟩

end TangleB
