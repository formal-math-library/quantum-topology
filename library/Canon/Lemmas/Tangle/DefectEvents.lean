/-
A time at which the projection of a family of tangles is not generic, all defects being
nondegenerate, is an event time.
-/
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Tangle.Events

/-!
# Nondegenerate defects are events

If all defects of the projection of the member `G e` of a family of tangles are nondegenerate and
lie over one point of the plane (`TangleB.HasNondegenerateDefects`), and the projection of `G e`
is not generic, then exactly one event happens at the time `e`
(`TangleB.HasNondegenerateDefects.isEventTime`): a cusp if there is one; otherwise a tangency if
there is one; otherwise a triple point.
-/

namespace TangleB

variable {a c : ℕ}

namespace HasNondegenerateDefects

variable {G : ℝ → TangleB a c} {e : ℝ}

/-- A cusp of a family with nondegenerate defects is a cusp event. -/
theorem isCuspEvent (h : HasNondegenerateDefects G e) {k : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain k) (h0 : deriv (projCurve G k e) t = 0) : IsCuspEvent G e k t where
  mem := ht
  deriv_eq_zero := h0
  injective_fderiv := (h.cusp k t ht h0).1
  det_ne_zero := (h.cusp k t ht h0).2
  alone k' t' ht' hp := h.cusp_alone k t k' t' ht ht' h0 hp

/-- A tangency of a family with nondegenerate defects and without cusps is a tangency event. -/
theorem isTangencyEvent (h : HasNondegenerateDefects G e)
    (hnc : ∀ k t, t ∈ familyDomain k → deriv (projCurve G k e) t ≠ 0)
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h₁ : t₁ ∈ familyDomain k₁) (h₂ : t₂ ∈ familyDomain k₂)
    (hne : familyCurve G k₁ e t₁ ≠ familyCurve G k₂ e t₂)
    (hp : projCurve G k₁ e t₁ = projCurve G k₂ e t₂)
    (hdet : det2 (deriv (projCurve G k₁ e) t₁) (deriv (projCurve G k₂ e) t₂) = 0) :
    IsTangencyEvent G e k₁ t₁ k₂ t₂ where
  mem₁ := h₁
  mem₂ := h₂
  ne := hne
  proj_eq := hp
  deriv_ne_zero₁ := hnc k₁ t₁ h₁
  deriv_ne_zero₂ := hnc k₂ t₂ h₂
  det_eq_zero := hdet
  injective_fderiv := h.tangency k₁ t₁ k₂ t₂ h₁ h₂ hne hp hdet
  injective_fderiv' := h.tangency k₂ t₂ k₁ t₁ h₂ h₁ hne.symm hp.symm (by
    unfold det2 at hdet ⊢
    linarith)
  alone k' t' ht' hp' := by
    by_contra hcon
    push Not at hcon
    refine (h.triple ![k₁, k₂, k'] ![t₁, t₂, t'] ?_ ?_ ?_).2 hdet
    · intro l
      fin_cases l
      · exact h₁
      · exact h₂
      · exact ht'
    · intro l l' hll
      fin_cases l <;> fin_cases l'
      · exact absurd rfl hll
      · exact hne
      · exact hcon.1.symm
      · exact hne.symm
      · exact absurd rfl hll
      · exact hcon.2.symm
      · exact hcon.1
      · exact hcon.2
      · exact absurd rfl hll
    · intro l
      fin_cases l
      · rfl
      · exact hp.symm
      · exact hp'

/-- A triple point of a family with nondegenerate defects, none of whose pairs of branches is
tangent, is a triple point event. -/
theorem isTripleEvent (h : HasNondegenerateDefects G e) {k : Fin 3 → Fin a ⊕ Fin c}
    {t : Fin 3 → ℝ} (hmem : ∀ l, t l ∈ familyDomain (k l))
    (hne : ∀ l l', l ≠ l' → familyCurve G (k l) e (t l) ≠ familyCurve G (k l') e (t l'))
    (hp : ∀ l, projCurve G (k l) e (t l) = projCurve G (k 0) e (t 0))
    (hdet : ∀ l l', l ≠ l' →
      det2 (deriv (projCurve G (k l) e) (t l)) (deriv (projCurve G (k l') e) (t l')) ≠ 0) :
    IsTripleEvent G e k t where
  mem := hmem
  ne := hne
  proj_eq := hp
  det_ne_zero := hdet
  injective_fderiv σ :=
    (h.triple (fun l => k (σ l)) (fun l => t (σ l)) (fun l => hmem _)
      (fun l l' hll => hne _ _ (σ.injective.ne hll))
      (fun l => (hp _).trans (hp _).symm)).1
  alone k' t' ht' hp' := by
    by_contra hcon
    push Not at hcon
    refine h.quad (Fin.cons k' k) (Fin.cons t' t) ?_ ?_ ?_
    · intro l
      refine Fin.cases ?_ (fun j => ?_) l
      · exact ht'
      · exact hmem j
    · intro l l'
      refine Fin.cases ?_ (fun j => ?_) l <;> refine Fin.cases ?_ (fun j' => ?_) l'
      · exact fun hll => absurd rfl hll
      · exact fun _ => hcon j'
      · exact fun _ => (hcon j).symm
      · exact fun hll => hne j j' fun hjj => hll (congrArg Fin.succ hjj)
    · intro l
      refine Fin.cases ?_ (fun j => ?_) l
      · rfl
      · exact (hp j).trans hp'.symm

/-- **A time with nondegenerate defects at which the projection is not generic is an event
time.**  All defects lie over one point of the plane, away from which the projection is generic;
over that point there is a cusp, or else a tangency, or else a triple point, and it is a
nondegenerate event. -/
theorem isEventTime (h : HasNondegenerateDefects G e) (hne : ¬ (G e).HasGenericProjection) :
    IsEventTime G e := by
  obtain ⟨x, hx⟩ := exists_isDefectOver_of_not_hasGenericProjection G hne
  refine ⟨x, genericOff_of_forall_isDefectOver G fun y hy => h.unique y x hy hx, ?_⟩
  by_cases hc : IsCuspOver G e x
  · obtain ⟨k, t, ht, hpx, h0⟩ := hc
    exact Or.inl ⟨k, t, h.isCuspEvent ht h0, hpx⟩
  have hnc : ∀ k t, t ∈ familyDomain k → deriv (projCurve G k e) t ≠ 0 := by
    intro k t ht h0
    have hy : IsDefectOver G e (projCurve G k e t) := Or.inl ⟨k, t, ht, rfl, h0⟩
    exact hc ⟨k, t, ht, h.unique _ x hy hx, h0⟩
  by_cases hta : IsTangencyOver G e x
  · obtain ⟨k₁, t₁, k₂, t₂, h₁, h₂, hne', hx₁, hx₂, hdet⟩ := hta
    exact Or.inr (Or.inl ⟨k₁, t₁, k₂, t₂,
      h.isTangencyEvent hnc h₁ h₂ hne' (hx₁.trans hx₂.symm) hdet, hx₁⟩)
  obtain ⟨k, t, hmem, hne', hpx⟩ := (hx.resolve_left hc).resolve_left hta
  exact Or.inr (Or.inr ⟨k, t, h.isTripleEvent hmem hne'
    (fun l => (hpx l).trans (hpx 0).symm)
    (fun l l' hll hdet => hta ⟨k l, t l, k l', t l', hmem l, hmem l', hne' l l' hll, hpx l,
      hpx l', hdet⟩), hpx 0⟩)

end HasNondegenerateDefects

end TangleB
