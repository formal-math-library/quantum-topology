import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram

/-!
# Plane diagrams and projections of links

A link of which a plane diagram is the projection is in general position, and the plane diagram
has as many crossings as a planar diagram code of the same projection.
-/

noncomputable section

namespace Canon

lemma eq_of_sameParam_of_mem_Ico {n : ℕ} {p q : Fin n × ℝ} (hp : p.2 ∈ Set.Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Set.Ico (0 : ℝ) 1) (h : SameParam p q) : p = q := by
  obtain ⟨h₁, k, hk⟩ := h
  have h0 : k = 0 := by
    have a : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.1, hq.2]
    have b : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hp.2, hq.1]
    rw [Int.cast_lt] at a b
    omega
  exact Prod.ext h₁ (by rw [hk, h0]; simp)

namespace PlaneDiagram

variable {D : PlaneDiagram} {L : Link} {e : Fin D.numComponents ≃ Fin L.numComponents}
  {h : Fin D.numComponents → CircleReparam}

/-- The parameter of the diagram over a parameter of the link. -/
def back (e : Fin D.numComponents ≃ Fin L.numComponents) (h : Fin D.numComponents → CircleReparam)
    (p : Fin L.numComponents × ℝ) : Fin D.numComponents × ℝ :=
  (e.symm p.1, (h (e.symm p.1)).symm.toFun p.2)

lemma shadow_eq_back (hs : ∀ i t, L.shadow (e i) ((h i).toFun t) = D.curve i t)
    (p : Fin L.numComponents × ℝ) :
    L.shadow p.1 p.2 = D.curve (back e h p).1 (back e h p).2 := by
  rw [← hs, back, Equiv.apply_symm_apply]
  exact congrArg _ ((h (e.symm p.1)).toFun_symm p.2).symm

lemma sameParam_back (p q : Fin L.numComponents × ℝ) :
    SameParam (back e h p) (back e h q) ↔ SameParam p q := by
  constructor
  · rintro ⟨h₁, k, hk⟩
    simp only [back] at h₁ hk
    have hpq := e.symm.injective h₁
    simp only [← hpq, ← CircleReparam.map_add_int] at hk
    exact ⟨hpq, k, (h (e.symm p.1)).symm.strictMono.injective hk⟩
  · rintro ⟨h₁, k, hk⟩
    exact ⟨congrArg e.symm h₁, k, by simp only [back, ← h₁, hk, CircleReparam.map_add_int]⟩

lemma deriv_shadow_back (hs : ∀ i t, L.shadow (e i) ((h i).toFun t) = D.curve i t)
    (p : Fin L.numComponents × ℝ) :
    deriv (L.shadow p.1) p.2 = deriv (h (e.symm p.1)).symm.toFun p.2 •
      deriv (D.curve (back e h p).1) (back e h p).2 := by
  have hf : L.shadow p.1 = D.curve (e.symm p.1) ∘ (h (e.symm p.1)).symm.toFun :=
    funext fun u => shadow_eq_back hs (p.1, u)
  rw [hf]
  exact ((D.differentiable_curve _ _).hasDerivAt.scomp p.2
    ((h (e.symm p.1)).symm.differentiable p.2).hasDerivAt).deriv

/-- A link of which a plane diagram is the projection is in general position. -/
theorem IsProjectionOf.isGeneric (hD : D.IsProjectionOf L) : L.IsGeneric := by
  obtain ⟨e, h, hs, -⟩ := hD
  refine ⟨fun i t => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h₁ => ?_⟩
  · rw [deriv_shadow_back hs (i, t)]
    exact smul_ne_zero ((h _).symm.deriv_pos t).ne' (D.deriv_ne_zero _ _)
  · rw [shadow_eq_back hs, shadow_eq_back hs] at h₁ h₂
    rcases D.no_triple _ _ _ h₁ h₂ with h' | h' | h' <;> rw [sameParam_back] at h'
    · exact Or.inl (eq_of_sameParam_of_mem_Ico hp hq h')
    · exact Or.inr (Or.inl (eq_of_sameParam_of_mem_Ico hp hr h'))
    · exact Or.inr (Or.inr (eq_of_sameParam_of_mem_Ico hq hr h'))
  · rw [shadow_eq_back hs, shadow_eq_back hs] at h₁
    rw [deriv_shadow_back hs, deriv_shadow_back hs]
    have := D.transverse _ _ h₁ fun h' =>
      hne (eq_of_sameParam_of_mem_Ico hp hq ((sameParam_back p q).1 h'))
    intro h0
    apply this
    have hl : ∀ (a b : ℝ) (u v : ℝ × ℝ),
        Link.planeCross (a • u) (b • v) = a * b * Link.planeCross u v := fun a b u v => by
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hl] at h0
    exact (mul_eq_zero.1 h0).resolve_left
      (mul_ne_zero ((h _).symm.deriv_pos _).ne' ((h _).symm.deriv_pos _).ne')

/-- A plane diagram and a planar diagram code of one projection have equally many crossings. -/
theorem IsProjectionOf.numCrossings_eq {C : LinkDiagram} (hD : D.IsProjectionOf L)
    (hC : C.IsProjectionOf L) : D.numCrossings = C.numCrossings := by
  obtain ⟨e, h, hs, -⟩ := hD
  obtain ⟨-, strand, hinj, hrange, hcr, -, -⟩ := hC
  have hmem : ∀ c b, (strand (c, b)).2 ∈ Set.Ico (0 : ℝ) 1 := fun c b =>
    ((hrange _).1 ⟨_, rfl⟩).1
  have hpair : ∀ c, SameParam (strand (c, true)) (strand (c, false)) → False := fun c hc =>
    Bool.noConfusion (congrArg Prod.snd
      (hinj (eq_of_sameParam_of_mem_Ico (hmem c true) (hmem c false) hc)))
  set f : Fin C.numCrossings → ℝ × ℝ := fun c =>
    L.shadow (strand (c, true)).1 (strand (c, true)).2 with hf
  have himg : D.crossings = Set.range f := by
    ext x
    constructor
    · rintro ⟨p, q, rfl, hq, hne⟩
      have hx : ∀ r : Fin D.numComponents × ℝ, ∃ r' : Fin L.numComponents × ℝ,
          r'.2 ∈ Set.Ico (0 : ℝ) 1 ∧ SameParam (back e h r') r := fun r => by
        refine ⟨(e r.1, Int.fract ((h r.1).toFun r.2)),
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
        have hs' : SameParam (e r.1, Int.fract ((h r.1).toFun r.2))
            (e r.1, (h r.1).toFun r.2) :=
          ⟨rfl, ⌊(h r.1).toFun r.2⌋, (Int.fract_add_floor _).symm⟩
        have h2 := (sameParam_back (e := e) (h := h) _ _).2 hs'
        refine h2.trans ?_
        refine ⟨by simp [back], 0, ?_⟩
        simp only [back, Equiv.symm_apply_apply, Int.cast_zero, add_zero]
        exact ((h r.1).strictMono.injective ((h r.1).toFun_symm _)).symm
      obtain ⟨p', hp', hpp⟩ := hx p
      obtain ⟨q', hq', hqq⟩ := hx q
      have hcp : ∀ {a b : Fin D.numComponents × ℝ}, SameParam a b →
          D.curve a.1 a.2 = D.curve b.1 b.2 := fun {a b} ⟨h₁, k, hk⟩ => by
        rw [← h₁, hk, D.curve_add_int]
      have hsp : L.shadow p'.1 p'.2 = D.curve p.1 p.2 := by rw [shadow_eq_back hs, hcp hpp]
      have hdp : L.IsDoublePoint p' := by
        refine ⟨q', hq', fun ⟨h₁, k, hk⟩ => hne ?_, ?_⟩
        · have : SameParam q' p' := ⟨h₁, k, hk⟩
          exact (hpp.symm.trans ((sameParam_back p' q').2 this.symm)).trans hqq
        · rw [hsp, shadow_eq_back hs, hcp hqq, hq]
      obtain ⟨⟨c, b⟩, hc⟩ := (hrange p').2 ⟨hp', hdp⟩
      refine ⟨c, ?_⟩
      rw [← hsp, ← hc]
      cases b
      · exact (hcr c).1
      · rfl
    · rintro ⟨c, rfl⟩
      exact ⟨back e h (strand (c, true)), back e h (strand (c, false)),
        (shadow_eq_back hs _).symm, by rw [← shadow_eq_back hs, hf]; exact (hcr c).1.symm,
        fun h' => hpair c ((sameParam_back _ _).1 h')⟩
  have hfinj : Function.Injective f := fun c c' hcc => by
    have h₁ := (shadow_eq_back hs (strand (c, true))).symm.trans
      ((hcr c).1.trans (shadow_eq_back hs (strand (c, false))))
    have h₂ := (shadow_eq_back hs (strand (c, true))).symm.trans
      (hcc.trans (shadow_eq_back hs (strand (c', true))))
    rcases D.no_triple _ _ _ h₁ h₂ with h' | h' | h' <;> rw [sameParam_back] at h'
    · exact (hpair c h').elim
    · exact congrArg Prod.fst (hinj (eq_of_sameParam_of_mem_Ico (hmem c true) (hmem c' true) h'))
    · exact (Bool.noConfusion (congrArg Prod.snd
        (hinj (eq_of_sameParam_of_mem_Ico (hmem c false) (hmem c' true) h'))))
  rw [numCrossings, himg, ← Set.image_univ, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ,
    Nat.card_fin]

end PlaneDiagram

end Canon
