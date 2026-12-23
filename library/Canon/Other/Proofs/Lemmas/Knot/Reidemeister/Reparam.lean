import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Codes of reparametrised links

Renumbering the components of a link and running through them with other parameters changes
neither its general position nor, up to renumbering of crossings, its code.
-/

noncomputable section

open Set

namespace Canon

lemma Link.planeCross_smul (a b : ℝ) (u v : ℝ × ℝ) :
    Link.planeCross (a • u) (b • v) = a * b * Link.planeCross u v := by
  simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The listed crossings of a link in general position are transversal. -/
lemma Link.IsCrossingList.planeCross_ne_zero {L : Link} {C : Type*}
    {P : C × Bool → Fin L.numComponents × ℝ} (hP : L.IsCrossingList P) (hL : L.IsGeneric) (c : C) :
    Link.planeCross (deriv (L.shadow (P (c, true)).1) (P (c, true)).2)
      (deriv (L.shadow (P (c, false)).1) (P (c, false)).2) ≠ 0 := by
  have hs := L.sameParam_fract'
  have := hL.transverse ((P (c, true)).1, Int.fract (P (c, true)).2)
    ((P (c, false)).1, Int.fract (P (c, false)).2)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun e => (hP.height_lt c).ne (by
      rw [L.curve_eq_of_sameParam (hs (P (c, true))), L.curve_eq_of_sameParam (hs (P (c, false))),
        e]))
    (by simpa only [← L.shadow_eq_of_sameParam (hs _)] using hP.shadow_eq c)
  simpa only [← L.deriv_shadow_eq_of_sameParam (hs _)] using this

variable {L M : Link} {e : Fin L.numComponents ≃ Fin M.numComponents}
  {h : Fin L.numComponents → CircleReparam}

namespace Link

/-- The parameter of a reparametrised copy of `L` that corresponds to a parameter of `L`. -/
def moveParam (e : Fin L.numComponents ≃ Fin M.numComponents)
    (h : Fin L.numComponents → CircleReparam) (p : Fin L.numComponents × ℝ) :
    Fin M.numComponents × ℝ :=
  (e p.1, (h p.1).toFun p.2)

lemma moveParam_surjective : Function.Surjective (moveParam e h) := by
  rintro ⟨j, s⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨t, rfl⟩ := (h i).surjective s
  exact ⟨(i, t), rfl⟩

lemma sameParam_moveParam (p q : Fin L.numComponents × ℝ) :
    SameParam (moveParam e h p) (moveParam e h q) ↔ SameParam p q := by
  constructor
  · rintro ⟨h₁, k, hk⟩
    have hpq : p.1 = q.1 := e.injective h₁
    simp only [moveParam, ← hpq, ← CircleReparam.map_add_int] at hk
    exact ⟨hpq, k, (h _).strictMono.injective hk⟩
  · rintro ⟨h₁, k, hk⟩
    exact ⟨congrArg e h₁, k, by simp only [moveParam, ← h₁, hk, CircleReparam.map_add_int]⟩

variable (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t)
include H

lemma curve_moveParam (p : Fin L.numComponents × ℝ) :
    M.curve (moveParam e h p).1 (moveParam e h p).2 = L.curve p.1 p.2 :=
  H p.1 p.2

lemma shadow_moveParam (p : Fin L.numComponents × ℝ) :
    M.shadow (moveParam e h p).1 (moveParam e h p).2 = L.shadow p.1 p.2 := by
  simp only [shadow, curve_moveParam H]

lemma deriv_shadow_moveParam (p : Fin L.numComponents × ℝ) :
    deriv (L.shadow p.1) p.2 = deriv (h p.1).toFun p.2 •
      deriv (M.shadow (moveParam e h p).1) (moveParam e h p).2 := by
  have hf : L.shadow p.1 = M.shadow (e p.1) ∘ (h p.1).toFun :=
    funext fun t => (shadow_moveParam H (p.1, t)).symm
  rw [hf]
  exact (((M.contDiff_shadow _).differentiable (by simp) _).hasDerivAt.scomp p.2
    ((h p.1).differentiable p.2).hasDerivAt).deriv

/-- The crossings of a reparametrised copy are the copies of the crossings. -/
lemma IsCrossingList.moveParam {C : Type*} {P : C × Bool → Fin L.numComponents × ℝ}
    (hP : L.IsCrossingList P) : M.IsCrossingList fun x => moveParam e h (P x) where
  shadow_eq c := by simpa only [shadow_moveParam H] using hP.shadow_eq c
  height_lt c := by simpa only [curve_moveParam H] using hP.height_lt c
  eq_of_sameParam x y hxy := hP.eq_of_sameParam x y ((sameParam_moveParam _ _).1 hxy)
  exists_of_meet p q := by
    obtain ⟨p, rfl⟩ := moveParam_surjective (e := e) (h := h) p
    obtain ⟨q, rfl⟩ := moveParam_surjective (e := e) (h := h) q
    simp only [shadow_moveParam H, curve_moveParam H, sameParam_moveParam]
    exact hP.exists_of_meet p q

/-- A reparametrised copy of a link in general position is in general position. -/
theorem IsGeneric.of_reparam (hL : L.IsGeneric) : M.IsGeneric := by
  obtain ⟨C, _, P, hP⟩ := hL.exists_finite_crossingList
  refine (hP.moveParam H).isGeneric (fun j s => ?_) fun c => ?_
  · obtain ⟨p, hp⟩ := moveParam_surjective (e := e) (h := h) (j, s)
    have := hL.immersed p.1 p.2
    rw [deriv_shadow_moveParam H, hp] at this
    exact (smul_ne_zero_iff.1 this).2
  · have := hP.planeCross_ne_zero hL c
    simp only [deriv_shadow_moveParam H, planeCross_smul] at this
    exact right_ne_zero_of_mul this

end Link

/-- Codes of a link and of a reparametrised copy are isomorphic. -/
theorem LinkDiagram.IsProjectionOf.isIso_of_reparam {D D' : LinkDiagram}
    (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf M) : D.IsIso D' := by
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  refine isIso_of_crossingLists hD hD' (Fin.equiv_iff_eq.1 ⟨e⟩) hP (hP.moveParam H)
    (fun x y => e.apply_eq_iff_eq.symm) (fun x y z hy hz hlt => ?_) fun c => ?_
  · simp only [Link.moveParam, hy, hz]
    exact circleGap_lt_of_strictMono (h _).strictMono (h _).map_add_int hlt
  · rw [Link.deriv_shadow_moveParam H, Link.deriv_shadow_moveParam H, Link.planeCross_smul]
    exact mul_pos_iff_of_pos_left (mul_pos ((h _).deriv_pos _) ((h _).deriv_pos _))

end Canon
