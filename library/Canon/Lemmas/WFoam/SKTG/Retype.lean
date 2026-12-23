import Canon.Lemmas.WFoam.SKTG.Keep

/-!
# The relations of arrow diagrams do not see the types of the vertices

On orientable skeleta no relation depends on the types of the vertices, so changing the types
by a rule is a linear map of arrow diagrams.

## Main results

* `WFoamB.ArrowSpace.exists_retype`: the map.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **Changing the types of the vertices** by a rule that keeps their number. -/
theorem exists_retype (g : List Bool → List Bool) (hg : ∀ vs, (g vs).length = vs.length) :
    ∃ T : Raw K true →ₗ[K] Raw K true,
      ∀ d : Diagram Unit, T (of K true d) = of K true (d.setVertices (g d.vertices)) := by
  let φ : Diagram Unit → Raw K true := fun d => of K true (d.setVertices (g d.vertices))
  let P₀ := Finsupp.linearCombination K φ
  suffices H : ideal K true ≤ LinearMap.ker P₀ by
    refine ⟨(ideal K true).liftQ P₀ H, fun d => ?_⟩
    show P₀ (Finsupp.single d 1) = _
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ]
  have hv : ∀ {d : Diagram Unit}, d.Valid → (d.setVertices (g d.vertices)).Valid :=
    fun h => (valid_setVertices _ _ (hg _)).2 h
  have terms : ∀ (ts us : List (ℤ × Diagram Unit)),
      ts.map (fun t => (t.1, t.2.setVertices (g t.2.vertices))) = us →
      ArrowRel.formalSum K us ∈ ArrowRel K true → ArrowRel.formalSum K ts ∈ LinearMap.ker P₀ := by
    intro ts us hts hus
    have h0 : mk K true (ArrowRel.formalSum K us) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K true hus)
    rw [LinearMap.mem_ker, linearCombination_formalSum, ← h0, mk_formalSum, ← hts, List.map_map]
    rfl
  have mem : ∀ {d d' : Diagram Unit}, d.Valid → d'.Valid →
      (Same d d' ∨ ∃ σ : ℕ → ℕ, d' = d.mapMarks (Mark.map σ)) → of K true d = of K true d' :=
    fun h h' e => (Submodule.Quotient.eq _).2 (subset_ideal K true
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, h, h', e, rfl⟩)))))))
  refine (le_of_eq (ideal_eq_span K true)).trans (Submodule.span_le.2 fun r hr => ?_)
  refine forall_mem_arrowRel K true (P := fun r => r ∈ LinearMap.ker P₀)
    ?same ?rename ?tc ?fourT ?ri ?vi ?cp
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hr
  case same =>
    intro d d' hd hd' h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ]
    rw [show g d'.vertices = g d.vertices by rw [h.2.1]]
    exact mem (hv hd) ((valid_setVertices _ _ ((hg _).trans (congrArg List.length h.2.1.symm))).2
      hd') (Or.inl (h.setVertices _))
  case rename =>
    intro d σ hd hd'
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ]
    exact mem (hv hd) (hv hd') (Or.inr ⟨σ, rfl⟩)
  case tc =>
    intro d a b hd ha hb hab
    exact terms _ (ArrowRel.tcTerms (d.setVertices (g d.vertices)) a b) rfl
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, a, b, hv hd, Finset.mem_range.2 ha,
        Finset.mem_range.2 hb, hab, Or.inl rfl⟩))))))
  case fourT =>
    intro d a b hd ha hb hab
    exact terms _ (ArrowRel.fourTTerms (d.setVertices (g d.vertices)) a b) rfl
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, a, b, hv hd, Finset.mem_range.2 ha,
        Finset.mem_range.2 hb, hab, Or.inr rfl⟩))))))
  case ri =>
    intro d a hd ha
    exact terms _ (ArrowRel.riTerms (d.setVertices (g d.vertices)) a) rfl
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, _, a, hv hd, Finset.mem_range.2 ha, rfl⟩)))))
  case vi =>
    intro d v m hd hv' hm hw
    exact terms _ (ArrowRel.viTerms (d.setVertices (g d.vertices)) v m)
      (List.map_map.trans rfl)
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, v, m, hv hd,
        Finset.mem_range.2 (show v < (g d.vertices).length by rwa [hg]), hm, hw, rfl⟩))))
  case cp =>
    intro d k a hd hk ha
    rw [show Finsupp.single (ArrowRel.cpTerm d k a) (1 : K) =
      ArrowRel.formalSum K [(1, ArrowRel.cpTerm d k a)] by simp [ArrowRel.formalSum]]
    refine terms _ [(1, ArrowRel.cpTerm (d.setVertices (g d.vertices)) k a)] rfl ?_
    rw [show ArrowRel.formalSum K [(1, ArrowRel.cpTerm (d.setVertices (g d.vertices)) k a)] =
      Finsupp.single (ArrowRel.cpTerm (d.setVertices (g d.vertices)) k a) (1 : K) by
        simp [ArrowRel.formalSum]]
    exact Or.inl (Or.inl (Or.inr ⟨_, k, a, hv hd, Finset.mem_range.2 hk, Finset.mem_range.2 ha,
      rfl⟩))

end ArrowSpace

end WFoamB
