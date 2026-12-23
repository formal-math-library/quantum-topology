import Canon.Lemmas.WFoam.SKTG.UnknotRational

/-!
# The image of the value on the noose under `α`

The root `e^{-c/4} ν^{1/2}` goes to the root `exp (ι a₊ - t / 2)` of `exp (2 ι a₊ - t)`, the fold
of the series of a normalised vertex. So `α` of the value of knotted graphs on the noose is the
value of the expansion of foams on it (Bar-Natan–Dancso II, proof of Theorem 4.27).

## Main results

* `WFoamB.ArrowAlgebra.codeArrows_apply_eq_of_isRoot`: `α` of the root.
* `WFoamB.IsNooseValue.mk_alphaLin_eq_fillSeries`: agreement on the noose.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

open SKTG LoopCode StrandWords ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

namespace ArrowAlgebra

omit [CharZero K] in
/-- By RI the two directions of a short chord are twice the short arrow. -/
theorem flipSum_short : flipSum K (fun _ : Fin 1 => [Mark.over 0, Mark.under 0]) 1 =
    (2 : K) • of K (StrandDiagram.tree (0 : Fin 1) [0]) := by
  have hri := (respects_of (K := K)).ri (StrandDiagram.tree (0 : Fin 1) [0]) 0 (by decide)
  have e : of K (StrandDiagram.ofMarks fun _ : Fin 1 => [Mark.under 0, Mark.over 0]) =
      of K (StrandDiagram.tree (0 : Fin 1) [0]) := by
    rw [show StrandDiagram.ofMarks (fun _ : Fin 1 => [Mark.under 0, Mark.over 0]) =
        (StrandDiagram.tree (0 : Fin 1) [0]).reattach (Sum.inr 0) (Sum.inl 0) true by decide,
      show of K (StrandDiagram.tree (0 : Fin 1) [0]) =
        of K ((StrandDiagram.tree (0 : Fin 1) [0]).reattach (Sum.inr 0) (Sum.inl 0) false) from
          congrArg _ (by decide)]
    simpa [sumTerms, StrandDiagram.riTerms, ← sub_eq_add_neg, sub_eq_zero] using hri
  rw [flipSum, show (Finset.range 1).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
    two_smul]
  refine congrArg₂ (· + ·) (congrArg _ (by decide)) ?_
  exact (congrArg _ (by decide)).trans e

/-- A series in one letter and the wheels of it have no constant term. -/
theorem component_zero_wheelSum_evalSeries {c : PowerSeries K}
    (hc : PowerSeries.coeff 0 c = 0) :
    component (degreePart K 1) 0
      (wheelsOfTr (tr.mk (evalSeries c (Ass.gen (0 : Fin 1))))) = 0 := by
  rw [component_wheelSum, component_evalSeries_gen, hc, zero_smul, map_zero]

/-- **The root as arrows**: `α (e^{-c/4} ν^{1/2}) = exp (ι a₊) exp (-t / 2)`. -/
theorem codeArrows_apply_eq_of_isRoot {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    {ν n : ChordDiagram.Space.Completed K 1} (hν : IsNooseValue.IsUnknotInvariant K ν)
    (hn : IsNooseValue.IsRoot K ν n) {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K}
    (ha : IsDufloFunction u a) (m : ℕ) :
    β (n m : ChordDiagram.Space K 1) = component (degreePart K 1) m
      (exp (wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1))))) *
        exp (-((1 / 2 : K) • treeSeries (fun _ : Fin 1 => Ass.gen 0)))) := by
  let B : GradedCompletion (ChordDiagram.Space.degree K 1) →ₐ[K] Series K 1 :=
    GradedCompletion.map β fun d _ hx => codeArrows_mem_degreePart hβ d hx
  let eqv := ChordDiagram.Space.Completed.equivGradedCompletion (R := K)
  set E : Series K 1 := wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1))))
  set t : Series K 1 := treeSeries (fun _ : Fin 1 => Ass.gen 0)
  have hE : component (degreePart K 1) 0 E = 0 := component_zero_wheelSum_evalSeries (by
    rw [evenPart, PowerSeries.coeff_mk, PowerSeries.X_pow_dvd_iff.1 ha.1 0 two_pos, ite_self])
  have hg : ∀ d, component (gradedPart K (Fin 1)) d (Ass.gen (0 : Fin 1)) =
      if d = 1 then FreeAlgebra.ι K 0 else 0 := fun d => by
    have h := component_lift_gen_of_mem (FreeAlgebra.ι_mem_gradedPart_one (K := K) (0 : Fin 1)) d
    rwa [FreeAlgebra.lift_ι_apply] at h
  have htree : treeMap K (0 : Fin 1) (FreeAlgebra.ι K 0) =
      of K (StrandDiagram.tree (0 : Fin 1) [0]) := by
    have e : FreeAlgebra.basisFreeMonoid K (Fin 1) (FreeMonoid.ofList [0]) =
        FreeAlgebra.ι K 0 := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    rw [← e, treeMap_basis]
  have ht : B (ChordDiagram.thetaSeries K (1 / 2 : K)) = t := by
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_map, component_treeSeries, Fin.sum_univ_one, hg]
    change β (PowerSeries.coeff d (PowerSeries.monomial 1 _)) = _
    rw [PowerSeries.coeff_monomial]
    by_cases hd : d = 1
    · rw [if_pos hd, if_pos hd, map_smul, htree,
        show (ChordDiagram.theta) = ChordDiagram.OnCircles.mk ![[0, 0]] (by decide) from rfl,
        hβ _ _ [Mark.over 0, Mark.under 0] 1 id (by decide) (Set.injOn_id _) rfl, flipSum_short,
        smul_smul]
      norm_num
    · rw [if_neg hd, if_neg hd, map_zero, map_zero]
  have hN : B (eqv ν) = exp ((2 : K) • E) := GradedCompletion.ext fun d => by
    rw [GradedCompletion.component_map,
      ChordDiagram.Space.Completed.component_equivGradedCompletion,
      codeArrows_apply_eq_exp hβ hν hu ha]
  set N : Series K 1 := B (eqv n) with hNdef
  have hcN : component (degreePart K 1) m N = β (n m : ChordDiagram.Space K 1) := by
    rw [hNdef, GradedCompletion.component_map,
      ChordDiagram.Space.Completed.component_equivGradedCompletion]
  have h0 : component (degreePart K 1) 0 N = 1 := by
    rw [hNdef, GradedCompletion.component_map,
      ChordDiagram.Space.Completed.component_equivGradedCompletion, hn.1, map_one]
  have ht0 : component (degreePart K 1) 0 t = 0 := by
    rw [component_treeSeries, Fin.sum_univ_one, hg, if_neg zero_ne_one, map_zero]
  have hsq : N * N * exp t = exp E * exp E := by
    have h := congrArg (fun x => B (eqv x)) hn.2
    simp only [map_mul, IsNooseValue.expChord, eqv, AlgEquiv.apply_symm_apply,
      ChordDiagram.expTheta] at h
    rw [show B (exp (ChordDiagram.thetaSeries K (1 / 2 : K))) =
      exp (B (ChordDiagram.thetaSeries K (1 / 2 : K))) from GradedCompletion.map_exp _ _ _,
      ht, hN, two_smul, GradedCompletion.exp_add hE hE (Commute.refl _)] at h
    exact h
  set h' : Series K 1 := -((1 / 2 : K) • t)
  have hh : component (degreePart K 1) 0 h' = 0 := by
    rw [map_neg, map_smul, ht0, smul_zero, neg_zero]
  have hht : component (degreePart K 1) 0 (h' + h') = 0 := by rw [map_add, hh, add_zero]
  have h1 : exp h' * exp h' * exp t = 1 := by
    rw [← GradedCompletion.exp_add hh hh (Commute.refl _),
      ← GradedCompletion.exp_add hht ht0 (commute_series_one _ _),
      show h' + h' + t = 0 by simp only [h']; module, GradedCompletion.exp_zero]
  set F : Series K 1 := exp E * exp h' with hF
  have hFF : F * F * exp t = exp E * exp E := by
    rw [hF, (commute_series_one (exp h') (exp E)).mul_mul_mul_comm, mul_assoc, h1, mul_one]
  have hut : IsUnit (exp t) :=
    GradedCompletion.isUnit_of_component_zero_eq_one _ (GradedCompletion.component_zero_exp t)
  have heq : N * N = F * F := hut.mul_left_inj.1 (hsq.trans hFF.symm)
  have hF0 : component (degreePart K 1) 0 F = 1 := by
    rw [hF, GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      GradedCompletion.component_zero_exp, GradedCompletion.component_zero_exp, one_mul]
  have hu2 : IsUnit ((2 : K)⁻¹ • (N + F)) :=
    GradedCompletion.isUnit_of_component_zero_eq_one _ (by
      rw [map_smul, map_add, h0, hF0, ← two_smul K (1 : ArrowAlgebra K 1), smul_smul,
        inv_mul_cancel₀ (two_ne_zero' K), one_smul])
  have hz : (N - F) * ((2 : K)⁻¹ • (N + F)) = 0 := by
    rw [mul_smul_comm, sub_mul, mul_add, mul_add, (commute_series_one F N).eq, heq]
    abel_nf
    rw [smul_zero]
  have hNF : N = F := sub_eq_zero.1 (hu2.mul_left_eq_zero.1 hz)
  rw [← hcN, hNF]

end ArrowAlgebra

namespace IsNooseValue

/-- **Compatibility at the noose.** For a normalised solution, `α` of the value on the noose is
the fold of the series of the vertex on the loop, the value of the expansion of foams. -/
theorem mk_alphaLin_eq_fillSeries
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m} (hn : IsNooseValue K Zu)
    {u : tder K 2} (hu : IsSolution u)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    {b : tr K (Fin 2)} {D : tder K 2}
    (hD : (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)))
    (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0))) {m : ℕ} {c : ChordRel.Diag →₀ K}
    (hc : ChordSpace.mk K c = (Zu sKTG.noose.1 sKTG.noose.2 m).1) :
    ArrowSpace.mk K true (IsCompatible.alphaLin K c) =
      ArrowSpace.fillSeries K true SKTG.nooseFrame
        (foldSeries K (exp (wheelsOfTr b + upper D 0))) m := by
  obtain ⟨ν, n, hν, hroot, hterm⟩ := hn
  obtain ⟨s, -, hns, hZs⟩ := hterm m
  obtain ⟨β, hβ⟩ := exists_codeArrows (K := K)
  obtain ⟨a, ha⟩ := hu.2
  have hex : ∀ w : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w}, ∃ cw : ChordRel.Diag →₀ K,
      ChordSpace.mk K cw = ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)) := fun w => by
    unfold ChordSpace.of
    exact ⟨_, rfl⟩
  choose cw hcw using hex
  have hc' : ChordSpace.mk K c = ChordSpace.mk K (s.sum fun w r => r • cw w) := by
    rw [hc, hZs, map_finsuppSum]
    exact Finsupp.sum_congr fun w _ => by rw [map_smul, hcw]
  rw [IsCompatible.mk_alphaLin_eq hc', foldSeries_eq_of_isVertexSeries hu ha h1 hD hV,
    ArrowSpace.fillSeries, ← codeArrows_apply_eq_of_isRoot hβ hν hroot hu ha, hns,
    map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, ← mk_alphaLin_codeDiagram hβ w.2 (hcw w)]

end IsNooseValue

end WFoamB
