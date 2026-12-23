/-
The edges of a stack of ribbon tangles.
-/
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonTangleFunctor.EdgeMap
import Canon.Models.TangleStacking.TangleCategory

/-!
# The edges of stacked ribbon tangles

The edges of the product of two ribbon tangles are the edges of the two factors, squeezed into the
two halves of the slab.

## Main results

* `RibbonTangle.edgeFigure_stackTangle`
-/

open Set Topology RibbonGraphB TangleStacking TangleStacking.ChainWalk
open scoped unitInterval

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u}

/-- Every point of a ribbon tangle is a point of a component with parameters in `[0, 1]`. -/
theorem exists_sheet_eq (T : RibbonTangle V)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, T.sheet c (t, s) = T.toFun x := by
  rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
  · exact ⟨.inl b, t, t.2, s, s.2, by simp [sheet]⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have hpi := Real.two_pi_pos
    refine ⟨.inr j, Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, s,
      s.2, ?_⟩
    have h1 : 2 * Real.pi * Int.fract (θ / (2 * Real.pi)) =
        θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ hpi.ne']
      ring
    simp only [sheet, h1, Circle.periodic_exp.sub_int_mul_eq, projIcc_val]

/-- Every point of a tangle that is assembled from coloured paths lies on one of them. -/
theorem exists_path_of_isAssembledFrom {T : RibbonTangle V} {F : Set ((I → ℝ × ℝ × ℝ) × V)}
    (h : T.IsAssembledFrom F) (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    ∃ q ∈ F, q.1 0 = T.toFun x := by
  have h1 : ∃ c, (fun _ => x) ∈ RibbonTangle.forwardPaths c := by
    rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
    · exact ⟨.inl b, ContinuousMap.const _ t, ContinuousMap.const _ s, monotone_const,
        monotone_const, rfl⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨.inr j, ContinuousMap.const _ θ, ContinuousMap.const _ s, monotone_const,
        monotone_const, rfl⟩
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, u, -, -, -, hu⟩ := h.2 _ (mem_iUnion.2 ⟨c, _, hc, rfl⟩)
  exact ⟨_, hu 0, rfl⟩

variable {K L : RibbonTangle V} {h : K.target = L.source}

/-- A squeezed band of a factor is a piece of a component of the stack. -/
theorem exists_component_of_piece (p : StackPiece K L) :
    ∃ c, ∃ q : ℝ → ℝ, (stackTangle K L h).label c = pieceLabel K L p ∧ ContinuousOn q (Icc 0 1) ∧
      MonotoneOn q (Icc 0 1) ∧ ∀ t s : I, (q t, (s : ℝ)) ∈ (stackTangle K L h).strip c ∧
        pieceVal K L p t s = (stackTangle K L h).sheet c (q t, s) := by
  by_cases hp : OnPath (stackNext K L h) p
  · obtain ⟨i, j, hj, rfl⟩ := exists_bandChain_of_onPath hp
    obtain ⟨τ, hτ, hval⟩ := stackBand_piece_path i hj (ContinuousMap.id I) monotone_id
    refine ⟨.inl i, fun t => τ (projIcc 0 1 zero_le_one t), (bandLabel_const i j hj).symm,
      (continuous_subtype_val.comp (τ.continuous.comp continuous_projIcc)).continuousOn,
      (hτ.comp (monotone_projIcc zero_le_one)).monotoneOn _, fun t s => ⟨⟨?_, s.2⟩, ?_⟩⟩
    · exact Subtype.coe_prop _
    · simp only [sheet, projIcc_val]
      exact (hval t s).symm
  · set x : CyclePoint (stackNext K L h) := ⟨p, hp⟩
    set z : StackCycleClass K L h := Quotient.mk _ x
    set k := Fintype.equivFin (StackCycleClass K L h) z with hk
    have hrep : (stackCycle K L h).SameCycle (cycleRep K L h k) x := by
      simp only [cycleRep, hk, Equiv.symm_apply_apply]
      exact Quotient.exact (Quotient.out_eq z)
    obtain ⟨j, -, hj⟩ := hrep.exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hj
    have hL : (0 : ℝ) < cycleLen partialInj_stackNext (cycleRep K L h k) := by
      exact_mod_cast cycleLen_pos partialInj_stackNext _
    set M := (cycleLen partialInj_stackNext (cycleRep K L h k) : ℝ)
    refine ⟨.inr ((annEquiv K L h).symm (.inr k)), fun t => (j + t) / M, ?_, by fun_prop,
      fun t _ t' _ htt => div_le_div_of_nonneg_right (by linarith) hL.le,
      fun t s => ⟨⟨mem_univ _, s.2⟩, ?_⟩⟩
    · show annLabel K L h (annEquiv K L h ((annEquiv K L h).symm (.inr k))) = _
      rw [Equiv.apply_symm_apply]
      show pieceLabel K L (cycleRep K L h k).1 = pieceLabel K L x.1
      rw [← pieceLabel_iterate (cycleRep K L h k) j, hj]
    · simp only [sheet, projIcc_val]
      show _ = annVal K L h (annEquiv K L h ((annEquiv K L h).symm (.inr k))) _
      rw [Equiv.apply_symm_apply]
      show _ = circleLift (cycleAnn K L h k) _
      rw [circleLift_exp (cycleAnn_periodic k)]
      have hx : M * (2 * Real.pi * ((j + t) / M) / (2 * Real.pi)) = j + (t : ℝ) := by
        have := Real.two_pi_pos
        field_simp
      show _ = cycleGlue K L h (cycleRep K L h k)
        (M * (2 * Real.pi * ((j + t) / M) / (2 * Real.pi)), (s : ℝ))
      rw [hx, cycleGlue_coe _ j (by linarith [t.2.1]) (by linarith [t.2.2]) s, hj]
      congr 1
      exact Subtype.ext (by simp)

/-- An annulus of a factor is an annulus of the stack. -/
theorem exists_component_of_annulus (a : Fin K.annuli ⊕ Fin L.annuli) :
    ∃ j, (stackTangle K L h).label (.inr j) = annLabel K L h (.inl a) ∧
      ∀ p, (stackTangle K L h).toFun (.inr (j, p)) = annVal K L h (.inl a) p :=
  ⟨(annEquiv K L h).symm (.inl a),
    congrArg (annLabel K L h) (Equiv.apply_symm_apply _ _),
    fun p => congrArg (fun k => annVal K L h k p) (Equiv.apply_symm_apply _ _)⟩

/-- **The edges of a stack** are the edges of the two factors, squeezed to the two halves of the
slab. -/
theorem edgeFigure_stackTangle : (stackTangle K L h).edgeFigure =
    mapPoint (squeeze false) '' K.edgeFigure ∪ mapPoint (squeeze true) '' L.edgeFigure := by
  have hlow : squeeze false = lowerSqueeze := by
    funext p
    simp [squeeze, lowerSqueeze, level]
  have hup : squeeze true = upperSqueeze := rfl
  have key := edgeFigure_eq_of_param (T' := stackTangle K L h) (S := fun i => bif i then L else K)
    (G := squeeze) (fun i => (contDiff_squeeze i).differentiable (by simp))
    (fun i p => by rw [fderiv_squeeze]; exact squeezeL_injective) ?_ ?_
  · rw [key, union_comm, union_eq_iUnion]
    exact iUnion_congr fun i => by cases i <;> rfl
  · have hp := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) => projIcc_of_mem zero_le_one ht
    have hann : ∀ i (c : Fin (bif i then L else K).annuli) (a : Fin K.annuli ⊕ Fin L.annuli),
        annLabel K L h (.inl a) = (bif i then L else K).label (.inr c) →
        (∀ p, annVal K L h (.inl a) p = squeeze i ((bif i then L else K).toFun (.inr (c, p)))) →
        ∃ c', ∃ q : ℝ → ℝ, (stackTangle K L h).label c' = (bif i then L else K).label (.inr c) ∧
          ContinuousOn q (Icc 0 1) ∧ MonotoneOn q (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (q t, s) ∈ (stackTangle K L h).strip c' ∧
            squeeze i ((bif i then L else K).sheet (.inr c) (t, s)) =
              (stackTangle K L h).sheet c' (q t, s) := fun i c a hl hv => by
      obtain ⟨j, hj, hj'⟩ := exists_component_of_annulus (h := h) a
      exact ⟨.inr j, _root_.id, hj.trans hl, continuousOn_id, monotoneOn_id, fun t _ s hs =>
        ⟨⟨mem_univ _, hs⟩, ((hj' _).trans (hv _)).symm⟩⟩
    rintro (_ | _) (b | a)
    · obtain ⟨c, q, hl, hq, hm, he⟩ := exists_component_of_piece (h := h) (.inl b)
      refine ⟨c, q, hl, hq, hm, fun t ht s hs => ⟨(he ⟨t, ht⟩ ⟨s, hs⟩).1, ?_⟩⟩
      refine Eq.trans ?_ (he ⟨t, ht⟩ ⟨s, hs⟩).2
      rw [hlow, ← hp ht, ← hp hs]
      rfl
    · exact hann false a (.inl a) rfl fun p => by rw [hlow]; rfl
    · obtain ⟨c, q, hl, hq, hm, he⟩ := exists_component_of_piece (h := h) (.inr b)
      refine ⟨c, q, hl, hq, hm, fun t ht s hs => ⟨(he ⟨t, ht⟩ ⟨s, hs⟩).1, ?_⟩⟩
      refine Eq.trans ?_ (he ⟨t, ht⟩ ⟨s, hs⟩).2
      rw [← hp ht, ← hp hs]
      rfl
    · exact hann true a (.inr a) rfl fun p => rfl
  · intro c t ht
    obtain ⟨y, hy⟩ : ∃ y, (stackTangle K L h).toFun y = (stackTangle K L h).sheet c (t, 0) := by
      rcases c with b | j <;> exact ⟨_, rfl⟩
    obtain ⟨q, hq, hq'⟩ := exists_path_of_isAssembledFrom (isStacking_stackTangle K L h) y
    rw [← hy, ← hq']
    rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq
    · obtain ⟨c, t, ht, s, hs, he⟩ := exists_sheet_eq K (γ 0)
      exact ⟨false, c, t, ht, s, hs, by rw [hlow]; exact congrArg lowerSqueeze he⟩
    · obtain ⟨c, t, ht, s, hs, he⟩ := exists_sheet_eq L (γ 0)
      exact ⟨true, c, t, ht, s, hs, congrArg upperSqueeze he⟩

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
