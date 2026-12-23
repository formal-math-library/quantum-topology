import Canon.Other.Proofs.Lemmas.Knot.PlaneIsotopy
import Canon.Other.Proofs.Lemmas.Knot.PlaneProjection

/-!
# Moved diagrams

A diagram carried along by an isotopy of the plane and reparametrised is a diagram isotopic to it;
diagrams of one link are isotopic.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A stage of an isotopy multiplies cross products by positive numbers. -/
lemma PlaneIsotopy.planeCross_fderiv (ψ : PlaneIsotopy) (t : ℝ) (x u v : ℝ × ℝ) :
    Link.planeCross (fderiv ℝ (ψ.toFun t) x u) (fderiv ℝ (ψ.toFun t) x v) =
      ψ.jacobian t x * Link.planeCross u v :=
  planeCross_map _ u v

namespace PlaneDiagram

variable {D D' : PlaneDiagram} {L : Link}

/-- Diagrams of one link are isotopic. -/
theorem IsProjectionOf.isIsotopic_diagram (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L) :
    D.IsIsotopic D' := by
  obtain ⟨e, h, hs, ho⟩ := hD
  obtain ⟨e', h', hs', ho'⟩ := hD'
  let g : Fin D.numComponents → CircleReparam := fun i =>
    (h i).trans (h' (e'.symm (e i))).symm
  have hg : ∀ i t, (h' (e'.symm (e i))).toFun ((g i).toFun t) = (h i).toFun t := fun i t =>
    (h' (e'.symm (e i))).toFun_symm _
  have hc : ∀ i t, D'.curve (e.trans e'.symm i) ((g i).toFun t) = D.curve i t := fun i t => by
    rw [← hs', ← hs, Equiv.trans_apply, hg, Equiv.apply_symm_apply]
  refine ⟨e.trans e'.symm, PlaneIsotopy.refl, g, fun i t => ⟨(hc i t).symm, ?_⟩⟩
  have key : ∀ (p q : Fin D.numComponents × ℝ), D.curve p.1 p.2 = D.curve q.1 q.2 →
      ¬ SameParam p q → (D.IsOver p.1 p.2 ↔
        D'.IsOver (e.trans e'.symm p.1) ((g p.1).toFun p.2)) := fun p q hpq hne => by
    rw [ho p q hpq hne, ho' (e.trans e'.symm p.1, (g p.1).toFun p.2)
      (e.trans e'.symm q.1, (g q.1).toFun q.2) (by simp only [hc, hpq])
      fun h₀ => hne ((CircleReparam.sameParam_iff (e.trans e'.symm) g p q).1 h₀)]
    simp only [Equiv.trans_apply, hg, Equiv.apply_symm_apply]
  constructor
  · intro hover
    obtain ⟨q, hq, hne⟩ := D.over_double (i, t) hover
    exact (key (i, t) q hq hne).1 hover
  · intro hover
    obtain ⟨⟨j, s⟩, hq, hne⟩ := D'.over_double (e.trans e'.symm i, (g i).toFun t) hover
    obtain ⟨k, rfl⟩ := (e.trans e'.symm).surjective j
    obtain ⟨u, rfl⟩ := (g k).surjective s
    simp only [hc] at hq
    exact (key (i, t) (k, u) hq fun h₀ => hne ((CircleReparam.sameParam_iff _ g _ _).2 h₀)).2 hover

/-- A diagram of a link, moved by an isotopy of the plane and traversed by given
reparametrisations of the components of the link. -/
theorem IsProjectionOf.exists_moved (hD : D.IsProjectionOf L) (ψ : PlaneIsotopy)
    (g : Fin L.numComponents → CircleReparam) :
    ∃ (E : PlaneDiagram) (e : Fin L.numComponents ≃ Fin E.numComponents), D.IsIsotopic E ∧
      (∀ i t, E.curve (e i) t = ψ.toFun 1 (L.shadow i ((g i).toFun t))) ∧
      ∀ p q : Fin L.numComponents × ℝ, E.curve (e p.1) p.2 = E.curve (e q.1) q.2 →
        ¬ SameParam p q → (E.IsOver (e p.1) p.2 ↔
          L.curve q.1 ((g q.1).toFun q.2) 2 < L.curve p.1 ((g p.1).toFun p.2) 2) := by
  obtain ⟨e₀, h₀, hs, ho⟩ := hD
  let k : Fin D.numComponents → CircleReparam := fun i => (g (e₀ i)).trans (h₀ i).symm
  have hk : ∀ i t, (h₀ i).toFun ((k i).toFun t) = (g (e₀ i)).toFun t := fun i t =>
    (h₀ i).toFun_symm _
  have hs' : ∀ p q : Fin D.numComponents × ℝ,
      SameParam (p.1, (k p.1).toFun p.2) (q.1, (k q.1).toFun q.2) ↔ SameParam p q :=
    CircleReparam.sameParam_iff (Equiv.refl _) k
  have hd : ∀ i t, HasDerivAt (fun u => ψ.toFun 1 (D.curve i ((k i).toFun u)))
      (fderiv ℝ (ψ.toFun 1) (D.curve i ((k i).toFun t))
        (deriv (k i).toFun t • deriv (D.curve i) ((k i).toFun t))) t := fun i t =>
    ((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((D.differentiable_curve i _).hasDerivAt.scomp t ((k i).differentiable t).hasDerivAt)
  have hzero : ∀ i t, fderiv ℝ (ψ.toFun 1) (D.curve i ((k i).toFun t))
      (deriv (k i).toFun t • deriv (D.curve i) ((k i).toFun t)) ≠ 0 := fun i t h0 => by
    set w := deriv (k i).toFun t • deriv (D.curve i) ((k i).toFun t) with hw
    have hw0 : w = 0 := by
      have h := fun v => ψ.planeCross_fderiv 1 (D.curve i ((k i).toFun t)) w v
      rw [h0] at h
      have h1 := h (1, 0)
      have h2 := h (0, 1)
      simp [Link.planeCross, ψ.jacobian_ne_zero] at h1 h2
      exact Prod.ext h2 h1
    exact smul_ne_zero ((k i).deriv_pos t).ne' (D.deriv_ne_zero i _) (hw ▸ hw0)
  let E : PlaneDiagram :=
    { numComponents := D.numComponents
      curve := fun i t => ψ.toFun 1 (D.curve i ((k i).toFun t))
      IsOver := fun i t => D.IsOver i ((k i).toFun t)
      smooth := fun i => (ψ.smooth_at 1).comp ((D.smooth i).comp (k i).smooth)
      periodic := fun i t => by simp only [(k i).map_add_one, D.periodic i _]
      deriv_ne_zero := fun i t => (hd i t).deriv ▸ hzero i t
      no_triple := fun p q r h₁ h₂ => by
        simpa [hs'] using D.no_triple (p.1, (k p.1).toFun p.2) (q.1, (k q.1).toFun q.2)
          (r.1, (k r.1).toFun r.2) (ψ.injective_at 1 h₁) (ψ.injective_at 1 h₂)
      transverse := fun p q hpq hne => by
        have hx := ψ.injective_at 1 hpq
        rw [(hd p.1 p.2).deriv, (hd q.1 q.2).deriv, hx, ψ.planeCross_fderiv]
        refine mul_ne_zero (ψ.jacobian_ne_zero _ _) ?_
        have h := D.transverse (p.1, (k p.1).toFun p.2) (q.1, (k q.1).toFun q.2) hx
          fun h' => hne ((hs' p q).1 h')
        have hl : ∀ (a b : ℝ) (u v : ℝ × ℝ),
            Link.planeCross (a • u) (b • v) = a * b * Link.planeCross u v := fun a b u v => by
          simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hl]
        exact mul_ne_zero (mul_ne_zero ((k p.1).deriv_pos _).ne' ((k q.1).deriv_pos _).ne') h
      over_iff := fun p q hpq hne => D.over_iff (p.1, (k p.1).toFun p.2)
        (q.1, (k q.1).toFun q.2) (ψ.injective_at 1 hpq) fun h' => hne ((hs' p q).1 h')
      over_double := fun p hp => by
        obtain ⟨⟨j, s⟩, hq, hne⟩ := D.over_double (p.1, (k p.1).toFun p.2) hp
        obtain ⟨u, rfl⟩ := (k j).surjective s
        exact ⟨(j, u), congrArg (ψ.toFun 1) hq, fun h' => hne ((hs' p (j, u)).2 h')⟩ }
  refine ⟨E, e₀.symm, ⟨Equiv.refl _, ψ, fun i => (k i).symm, fun i t => ?_⟩, fun i t => ?_,
    fun p q hpq hne => ?_⟩
  · have : (k i).toFun ((k i).symm.toFun t) = t := (k i).toFun_symm t
    simp [E, this]
  · show ψ.toFun 1 (D.curve (e₀.symm i) _) = _
    rw [← hs, hk, Equiv.apply_symm_apply]
  · have h := ho (e₀.symm p.1, (k (e₀.symm p.1)).toFun p.2)
      (e₀.symm q.1, (k (e₀.symm q.1)).toFun q.2) (ψ.injective_at 1 hpq)
      fun h' => hne (by simpa using (CircleReparam.sameParam_iff e₀.symm
        (fun i => k (e₀.symm i)) p q).1 h')
    simp only [hk, Equiv.apply_symm_apply] at h
    exact h

end PlaneDiagram

end Canon
