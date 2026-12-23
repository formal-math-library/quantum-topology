import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Annulus
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction

/-!
# Pure charges on a pair of pants

In the gauge theory of `ℤ/n` the pair of pants whose circles carry the pure charges `m + k`, `-m`
and `-k` has a non-zero space.
-/

open ModularFunctor.LabelSet DijkgraafWitten

namespace DijkgraafWitten

variable {n : ℕ} [NeZero n] (P : ModularFunctor.StandardSurface 3)

/-- The weight of a change of gauge on the pair of pants labelled `λ, μ̂, ν̂`. -/
lemma wt_pants (l m k : Lab n) (g : P.carrier → ZMod n) :
    wt n (P.labeled ![l, dual m, dual k]) g = chi n l.2 (g (bp _ (P.numbering 0))) *
      chi n (-m.2) (g (bp _ (P.numbering 1))) * chi n (-k.2) (g (bp _ (P.numbering 2))) := by
  have : Fintype P.boundaryIndex := Fintype.ofEquiv _ P.numbering
  show (∏ᶠ i : P.boundaryIndex, chi n ((![l, dual m, dual k] ∘ P.numbering.symm) i).2
    (g (bp P.toExtendedSurface i))) = _
  rw [finprod_eq_prod_of_fintype, ← Equiv.prod_comp P.numbering, Fin.prod_univ_three]
  simp [ModularFunctor.LabelSet.dual]

/-- Straight segments join the base points of the holes to that of the outer circle
inside the pair of pants, through `i`. -/
lemma joined_bp (j : Fin 3) :
    Joined (bp P.toExtendedSurface (P.numbering j)) (bp P.toExtendedSurface (P.numbering 0)) := by
  have hc : (P.circle (vtx 0) : ℂ) = 1 := by
    rw [P.circle_vertex (vtx 0) 0 rfl]; simp
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 6 ≤ ‖z + 1 / 3‖ → 1 / 6 ≤ ‖z - 1 / 3‖ →
      z ∈ ModularFunctor.modelSurface 3 := fun z h a b => ⟨h, fun i hi => by
    fin_cases i
    · exact absurd rfl hi
    · norm_num [ModularFunctor.modelCentre, ModularFunctor.modelRadius] at *; exact a
    · norm_num [ModularFunctor.modelCentre, ModularFunctor.modelRadius] at *; exact b⟩
  have hseg : ∀ u v : ℂ, segment ℝ u v ⊆ ModularFunctor.modelSurface 3 →
      JoinedIn (ModularFunctor.modelSurface 3) u v := fun u v => JoinedIn.of_segment_subset
  have bound : ∀ r : ℝ, ∀ z : ℂ, r ^ 2 ≤ z.re ^ 2 + z.im ^ 2 → 0 ≤ r → r ≤ ‖z‖ :=
    fun r z h hr => by
      rw [← abs_of_nonneg hr, Complex.norm_def, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [Complex.normSq_apply]; nlinarith)
  have key : ∀ u : ℝ, u = 1 ∨ u = -(1 / 6) →
      JoinedIn (ModularFunctor.modelSurface 3) (u : ℂ) Complex.I := by
    intro u hu
    refine hseg _ _ ?_
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine hmem _ ((convex_closedBall (0 : ℂ) 1) ?_ ?_ ha hb hab |> mem_closedBall_zero_iff.1)
      (bound _ _ ?_ (by norm_num)) (bound _ _ ?_ (by norm_num))
    · rcases hu with rfl | rfl <;> norm_num
    · simp
    all_goals
      obtain rfl : b = 1 - a := by linarith
      rcases hu with rfl | rfl <;> simp <;> nlinarith [sq_nonneg (1 - 2 * a), sq_nonneg a,
        mul_nonneg ha hb]
  have hb : ∀ i, (P.chart (bp P.toExtendedSurface (P.numbering i)) : ℂ) =
      ((![1, -(1 / 6), 1 / 2] i : ℝ) : ℂ) := fun i => by
    rw [bp, P.chart_param, hc]
    fin_cases i <;>
      norm_num [ModularFunctor.modelParam, ModularFunctor.modelCentre, ModularFunctor.modelRadius]
  have hj : ∀ i, JoinedIn (ModularFunctor.modelSurface 3)
      (P.chart (bp P.toExtendedSurface (P.numbering i)) : ℂ) Complex.I := fun i => by
    rw [hb]
    fin_cases i
    · exact key 1 (Or.inl rfl)
    · exact key _ (Or.inr rfl)
    · refine JoinedIn.trans (hseg _ (1 : ℂ) ?_) (by simpa using key 1 (Or.inl rfl))
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : b = 1 - a := by linarith
      refine hmem _ ((convex_closedBall (0 : ℂ) 1) (by norm_num) (by simp) ha hb hab |>
        mem_closedBall_zero_iff.1) (bound _ _ ?_ (by norm_num)) (bound _ _ ?_ (by norm_num)) <;>
        simp <;> nlinarith
  have h := ((hj j).trans (hj 0).symm).joined_subtype
  exact ⟨((h.somePath.map P.chart.symm.continuous).cast
    (P.chart.symm_apply_apply _).symm (P.chart.symm_apply_apply _).symm)⟩

/-- Pure charges that add up have a non-zero space on every pair of pants. -/
theorem nontrivial_Vsp_pants (m k : ZMod n) :
    Nontrivial (Vsp n (P.labeled ![((0, m + k) : Lab n), dual (0, m), dual (0, k)])) := by
  classical
  let Y := P.labeled ![((0, m + k) : Lab n), dual (0, m), dual (0, k)]
  let δ (j : Fin 3) := (joined_bp P j).somePath
  let φ : Coc (ZMod n) P.carrier → ℂ := fun ρ =>
    if ∀ i, hol P.toExtendedSurface i ρ = 0 then
      chi n m (ev ρ (δ 1)) * chi n k (ev ρ (δ 2)) else 0
  have hlab : ∀ i : P.boundaryIndex, (Y.label i).1 = 0 := fun i => by
    obtain ⟨j, rfl⟩ := P.numbering.surjective i
    simp only [Y, ModularFunctor.StandardSurface.labeled, Function.comp_apply,
      Equiv.symm_apply_apply]
    fin_cases j <;> simp [ModularFunctor.LabelSet.dual]
  have hφ : φ ∈ Vsp n Y := ⟨fun ρ g => ?_, fun ρ i hi => if_neg fun h => hi ((h i).trans (hlab i).symm)⟩
  · refine nontrivial_of_ne (⟨φ, hφ⟩ : Vsp n Y) 0 fun h => ?_
    have : φ 0 = (0 : ℂ) := congrFun (congrArg Subtype.val h) (0 : Coc (ZMod n) P.carrier)
    simp [φ, hol, ev, chi] at this
  revert ρ g
  show ∀ (ρ : Coc (ZMod n) P.carrier) (g : P.carrier → ZMod n), φ (ρ + cob g) =
    wt n (P.labeled ![((0, m + k) : Lab n), dual (0, m), dual (0, k)]) g * φ ρ
  intro ρ g
  simp only [φ, Annulus.hol_add_cob, wt_pants, ev_add, ev_cob]
  split_ifs
  · simp only [chi, ← AddChar.map_add_eq_mul]; congr 1; ring
  · rw [mul_zero]

end DijkgraafWitten
